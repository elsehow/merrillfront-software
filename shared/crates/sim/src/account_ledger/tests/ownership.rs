use super::*;
use domain::{
    contribution_share::{ContributionShare, ContributionShares},
    id::MemberId,
    tax_attribution::TaxAttribution,
};
use rust_decimal::Decimal;

fn joint() -> Ownership {
    let a = MemberId::from_path_local(1, 1);
    let b = MemberId::from_path_local(1, 2);
    let shares = ContributionShares::new(BTreeMap::from([
        (a, ContributionShare::new(Decimal::new(25, 2)).unwrap()),
        (b, ContributionShare::new(Decimal::new(75, 2)).unwrap()),
    ]))
    .unwrap();
    Ownership {
        filers: [a, b],
        taxable: TaxAttribution::joint(shares).unwrap(),
        wage_earner: a,
        opening_loss_owner: a,
        first_death: Some(FirstDeath {
            month: 5,
            died: a,
            elects_out_of_rollover: false,
        }),
    }
}

// Lean: Simulator/Death/Examples.lean, "Two US citizens resident in Canada"
// (the US counts half of a joint block, Canada the dead person's own share
// and rolls it over) and "A spouse not resident in Canada" (an election out,
// 70(6.2), deems it sold). It uses its own amounts; `lean_examples` runs the
// spec's.
#[test]
fn the_us_counts_half_but_canada_counts_the_quarter_contributed() {
    // The shares of Simulator/Death/Examples.lean. The US steps up half the remaining
    // gain. Canada either rolls the cost or deems one quarter sold at spot.
    for elects_out in [false, true] {
        let mut f = joint();
        f.first_death.as_mut().unwrap().elects_out_of_rollover = elects_out;
        let o = opening(vec![lot(Asset::Stock, 1_000_000., 200_000., 400_000.)]);
        let mut book = Ledger::open_attributed(&o, &rules(), &f).unwrap();
        book.pass_at_death(4, 0.5);
        assert_eq!((book.books[0].lot(0).1 / book.books[0].lot(0).0), 0.2);
        book.pass_at_death(5, 0.5);
        assert!(((book.books[0].lot(0).1 / book.books[0].lot(0).0) - 0.6).abs() < 1e-10);
        let deemed = if elects_out { 400_000. } else { 0. };
        assert_eq!(book.books[0].canadian_cost(1), 400_000. + deemed);
        assert_eq!(book.total(), 1_000_000.);
        book.close_tax_year(11, 0.5, false);
        assert_eq!(book.pending() > 0., elects_out);
        book.cashflow(1_000_000., 0.5, 12).unwrap();
        assert!((book.gains()[1][1] - 400_000.).abs() < 1e-6);
        assert_eq!(book.gains()[1][2], 1_600_000. - deemed);
    }
}

#[test]
fn the_survivor_of_a_sole_owner_is_assessed_as_one_filer_by_the_annual_engine() {
    use tax::engine::{
        Household,
        account::{self, Filer, Year},
    };
    let mut f = joint();
    f.taxable = TaxAttribution::SoleOwner(f.filers[0]);
    let mut o = opening(vec![lot(Asset::Stock, 1_000_000., 200_000., 400_000.)]);
    o.wage_usd = 90_000.;
    o.wage_cad = o.wage_usd;
    o.working_months = 36;
    let mut book = Ledger::open_attributed(&o, &rules(), &f).unwrap();
    book.cashflow(400_000., 1., 0).unwrap();
    book.set_payouts(0, [4000., 3000.]);
    book.pass_at_death(5, 1.);
    book.close_tax_year(11, 1., false);

    // All remaining lots pass at market in the US. Canada rolls over. The
    // survivor's year is a single return on what the lot realizes.
    book.set_pending(0.);
    book.cashflow(500_000., 1., 12).unwrap();
    let quote = book.tax_on_gains_to_date(1.);
    let cents = |dollars: f64| Decimal::new((dollars * 100.).round() as i64, 2);
    let [short, long, canada] = book.gains()[1].map(cents);
    book.close_tax_year(23, 1., false);
    assert_eq!(quote, book.pending());
    assert!(book.pending() > 0.);
    let [_, survivor] = f.filers;
    let single = Household::citizens_in_canada(&[(survivor, o.dates_of_birth[1], None)]);
    let tax = account::assess(
        &single,
        &Year {
            year: 2031,
            joint: false,
            joint_before: false,
            usd_per_cad: Decimal::ONE,
            filers: &[Filer {
                us_short: short,
                us_long: long,
                canada_gain: canada,
                ..Filer::default()
            }],
        },
    )
    .unwrap();
    near(
        book.pending(),
        tax.incremental_tax.to_string().parse().unwrap(),
    );
}

#[test]
fn only_survivor_losses_remain_after_the_final_joint_return() {
    let f = joint();
    let o = opening(vec![lot(Asset::Stock, 500_000., 500_000., 1_500_000.)]);
    let mut book = Ledger::open_attributed(&o, &rules(), &f).unwrap();
    book.cashflow(200_000., 1., 0).unwrap();
    book.pass_at_death(5, 1.);
    book.cashflow(100_000., 1., 8).unwrap();
    book.close_tax_year(11, 1., false);
    // Survivor contributed 75% before death and owns 100% after.
    // 0.5 * (0.75 * 400k + 200k) = 250k of Canadian net losses.
    assert_eq!(book.banks(), [[0.; 3], [0., 0., 250_000.]]);
}

#[test]
fn ownership_cannot_name_an_unassessed_third_person() {
    let mut f = joint();
    let o = opening(vec![]);
    let stranger = MemberId::from_path_local(1, 3);
    f.taxable = TaxAttribution::SoleOwner(stranger);
    assert!(Ledger::open_attributed(&o, &rules(), &f).is_err());
    let mut f = joint();
    f.first_death.as_mut().unwrap().died = stranger;
    assert!(Ledger::open_attributed(&o, &rules(), &f).is_err());
}

fn owner_opening(positions: &[Option<usize>]) -> OwnerOpening {
    let [a, b] = joint().filers;
    OwnerOpening {
        filers: [a, b],
        positions: positions.iter().map(|p| p.map(|i| [a, b][i])).collect(),
        purchase_owner: TaxAttribution::SoleOwner(a),
        cash_interest_owner: TaxAttribution::SoleOwner(b),
        wages_usd: [0.; 2],
        opening_loss_owner: b,
        first_death: None,
    }
}

fn near(got: f64, expected: f64) {
    assert!((got - expected).abs() < 1e-8, "{got} != {expected}");
}

#[test]
fn highest_us_cost_lots_sell_first_and_canadian_cost_pools_by_filer() {
    let mut recent = lot(Asset::Stock, 100., 80., 200.);
    recent.acquired = Some(Date::from_ymd(2029, 12, 1).unwrap());
    let o = opening(vec![
        lot(Asset::Stock, 100., 20., 10.),
        lot(Asset::Stock, 100., 40., 50.),
        recent,
    ]);
    let facts = owner_opening(&[Some(0), Some(0), Some(1)]);
    let mut book = Ledger::open_with_owners(&o, &rules(), &facts).unwrap();
    assert_eq!(book.cashflow(150., 1., 0).unwrap(), 0.);
    near(book.gains()[0][1], 30.);
    near(book.gains()[0][2], 35.);
    near(book.gains()[1][0], 20.);
    near(book.gains()[1][2], -100.);
    near(book.books[STOCK].canadian_cost(0), 45.);
    near(book.books[STOCK].canadian_cost(1), 0.);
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
        lot(Asset::Stock, 300., 300., 300.),
        lot(Asset::Bond, 200., 100., 100.),
        held(0, Asset::Cash, 1200.),
        held(2, Asset::Stock, 300.),
    ]);
    let mut facts = owner_opening(&[Some(0), Some(1), Some(0), None, None]);
    facts.purchase_owner = joint().taxable;
    let mut paying = rules();
    paying.stock_payout_yield = 0.12;
    paying.bond_payout_yield = 0.06;
    paying.cash_interest = 1.01_f64.powi(12) - 1.;
    let mut book = Ledger::open_with_owners(&o, &paying, &facts).unwrap();
    book.grow([0.01, 0.005]);
    near(book.payouts()[0][0], 1.);
    near(book.payouts()[1][0], 3.);
    near(book.payouts()[0][1], 1.);
    near(book.payouts()[1][1], 12.);
    let cash = book.balances()[0][CASH];
    book.rebalance(book.stock_share(), 1., 1).unwrap();
    near(book.books[BOND].owned_units(0), 200. + cash * 0.25);
    near(book.books[BOND].owned_units(1), cash * 0.75);
    near(book.books[BOND].canadian_cost(0), 100. + cash * 0.25);
    near(book.books[BOND].canadian_cost(1), cash * 0.75);
    assert_eq!(book.cashflow(200., 1., 1).unwrap(), 0.);
    // The first owner takes $50 of proceeds and $40.08 of pooled
    // basis. The remaining fraction of a cent stays with the pool.
    near(book.gains()[0][2], 9.92);
    near(
        book.books[BOND].canadian_cost(0),
        100. + cash * 0.25 - 40.08,
    );
    near(book.gains()[1][2], 0.);
}

#[test]
fn wages_and_opening_losses_affect_the_assessment_of_the_named_filer() {
    let mut o = opening(vec![lot(Asset::Stock, 300_000., 0., 0.)]);
    o.wage_usd = 200_000.;
    o.wage_cad = o.wage_usd;
    o.working_months = 12;
    o.canadian_net_capital_loss = 40_000.;
    let quote = |wages_usd, loss_owner| {
        let mut facts = owner_opening(&[Some(0)]);
        facts.wages_usd = wages_usd;
        facts.opening_loss_owner = facts.filers[loss_owner];
        let mut book = Ledger::open_with_owners(&o, &rules(), &facts).unwrap();
        let deferred = book.deferred_gain_tax(0, 1., 1);
        book.cashflow(300_000., 1., 0).unwrap();
        assert_eq!(deferred, book.tax_on_gains_to_date(1.));
        book.close_tax_year(11, 1., false);
        assert_eq!(book.pending(), deferred);
        book.pending()
    };
    assert!(quote([180_000., 20_000.], 1) > quote([20_000., 180_000.], 1));
    assert!(quote([180_000., 20_000.], 1) > quote([180_000., 20_000.], 0));
}

// Lean: Core/Books/Examples.lean, "A death" (a sole owner's lot passes to the
// spouse, who keeps the US basis of their own lot and pools the Canadian cost)
// and "A pool reached in part" (an election out deems the lot sold at its
// value, which becomes the survivor's cost). Its amounts are its own.
#[test]
fn the_first_death_preserves_the_survivors_us_basis_and_merges_canadian_pools() {
    let o = opening(vec![
        lot(Asset::Stock, 100., 20., 50.),
        lot(Asset::Stock, 100., 80., 70.),
    ]);
    let facts = owner_opening(&[Some(0), Some(1)]);
    let mut book = Ledger::open_with_owners(&o, &rules(), &facts).unwrap();
    let death = FirstDeath {
        month: 5,
        died: facts.filers[0],
        elects_out_of_rollover: true,
    };
    book.set_first_death(Some(death)).unwrap();
    let mut independent = book.clone();
    independent.set_first_death(None).unwrap();
    independent.pass_at_death(5, 0.5);
    assert!(independent.set_first_death(Some(death)).is_err());
    independent
        .set_first_death(Some(FirstDeath { month: 6, ..death }))
        .unwrap();
    assert_eq!(
        (independent.books[STOCK].lot(0).1 / independent.books[STOCK].lot(0).0),
        0.2
    );
    book.pass_at_death(5, 0.5);
    assert_eq!(
        (book.books[STOCK].lot(0).1 / book.books[STOCK].lot(0).0),
        0.8
    );
    assert_eq!(
        (book.books[STOCK].lot(1).1 / book.books[STOCK].lot(1).0),
        1.
    );
    assert_eq!(book.books[STOCK].canadian_cost(0), 0.);
    assert_eq!(book.books[STOCK].canadian_cost(1), 270.);
    assert_eq!(book.gains(), [[0., 0., 150.], [0.; 3]]);
    assert_eq!(book.cashflow(100., 0.5, 6).unwrap(), 0.);
    // The inherited lot now sells first by US basis. Canada uses the
    // survivor's pooled cost over both lots after the transfer.
    assert_eq!(book.gains()[0], [0., 0., 150.]);
    assert_eq!(&book.gains()[1][..2], &[0.; 2]);
    near(book.gains()[1][2], 65.);
    assert!(book.set_first_death(Some(death)).is_err());
    book.set_first_death(None).unwrap();
}

#[test]
fn the_decedent_earns_wages_through_the_death_month_only() {
    let mut o = opening(vec![lot(Asset::Stock, 500_000., 0., 0.)]);
    o.wage_usd = 240_000.;
    o.wage_cad = o.wage_usd;
    o.working_months = 24;
    let mut facts = owner_opening(&[Some(0)]);
    facts.wages_usd[0] = o.wage_usd;
    let death = FirstDeath {
        month: 0,
        died: facts.filers[0],
        elects_out_of_rollover: false,
    };
    facts.first_death = Some(death);
    let mut model = Ledger::open_with_owners(&o, &rules(), &facts).unwrap();
    let early_quote = model.deferred_gain_tax(0, 1., 1);
    let mut no_death = model.clone();
    no_death.set_first_death(None).unwrap();
    assert_eq!(early_quote, no_death.deferred_gain_tax(0, 1., 1));
    let mut comparison = o.clone();
    comparison.wage_usd = 20_000.;
    comparison.wage_cad = comparison.wage_usd;
    let legacy = Ownership {
        filers: facts.filers,
        taxable: TaxAttribution::SoleOwner(death.died),
        wage_earner: death.died,
        opening_loss_owner: death.died,
        first_death: Some(death),
    };
    let mut benchmark = Ledger::open_attributed(&comparison, &rules(), &legacy).unwrap();
    assert!(early_quote > benchmark.deferred_gain_tax(0, 1., 1));
    for book in [&mut model, &mut benchmark] {
        book.cashflow(400_000., 1., 0).unwrap();
        book.pass_at_death(0, 1.);
        let quote = book.tax_on_gains_to_date(1.);
        book.close_tax_year(11, 1., false);
        assert_eq!(book.pending(), quote);
    }
    assert_eq!(model.pending(), benchmark.pending());
}

#[test]
fn explicit_opening_rejects_missing_ownership_and_inconsistent_wages() {
    let o = opening(vec![
        lot(Asset::Stock, 100., 100., 100.),
        held(0, Asset::Cash, 20.),
    ]);
    let r = rules();
    let mut facts = owner_opening(&[Some(0)]);
    assert!(Ledger::open_with_owners(&o, &r, &facts).is_err());
    facts.positions.push(Some(facts.filers[0]));
    assert!(Ledger::open_with_owners(&o, &r, &facts).is_err());
    facts.positions = vec![None, None];
    assert!(Ledger::open_with_owners(&o, &r, &facts).is_err());
    facts.positions[0] = Some(MemberId::from_path_local(1, 3));
    assert!(Ledger::open_with_owners(&o, &r, &facts).is_err());
    facts.positions[0] = Some(facts.filers[0]);
    facts.wages_usd[0] = 100.;
    assert!(Ledger::open_with_owners(&o, &r, &facts).is_err());
    facts.wages_usd = [-100., 100.];
    assert!(Ledger::open_with_owners(&o, &r, &facts).is_err());
}

#[test]
fn a_joint_payout_and_loss_keep_their_last_cent_at_transfer() {
    // At 50/50 the first owner receives 49 cents, the other 50.
    // Both give up 50 cents of basis. Dividing the combined loss again
    // would move the first owner's loss to the second.
    let o = opening(vec![lot(Asset::Stock, 0.99, 1., 1.)]);
    let mut facts = joint();
    facts.taxable = TaxAttribution::joint_and_several(facts.filers.into_iter().collect()).unwrap();
    let mut book = Ledger::open_attributed(&o, &rules(), &facts).unwrap();
    assert_eq!(book.cashflow(0.99, 1., 0).unwrap(), 0.);
    assert_eq!(book.rows()[0], [[-0.01, -0.01]]);
    assert_eq!(book.gains()[0][2], -0.01);
    let before = book.gains();
    // Payouts are whole cents already shared by the owners' units: a death
    // leaves them as they are.
    book.state.tallies.payouts = [[1, 0], [2, 0]];
    book.pass_at_death(5, 1.);
    assert_eq!(book.state.tallies.payouts, [[1, 0], [2, 0]]);
    assert_eq!(book.gains(), before);
}

#[test]
fn wages_follow_each_months_quote_and_each_branch_keeps_only_its_own_pay() {
    let o = opening(vec![]);
    let mut book = Ledger::open_with_owners(&o, &rules(), &owner_opening(&[])).unwrap();
    book.use_monthly_wages().unwrap();
    let first = Wages {
        usd: 0.,
        cad: 4000.,
    };
    let second = Wages {
        usd: 1500.,
        cad: 0.,
    };
    let off = Wages::default();
    book.record_wages(0, 0.75, Some([first, second]));
    book.pass_at_death(0, 0.75);
    let mut branch = book.clone();
    book.record_wages(1, 0.5, Some([off, second.earned(0.5)]));
    book.pass_at_death(1, 0.5);
    book.record_wages(2, 0.5, Some([first, off]));
    branch.record_wages(1, 1., Some([off, off]));
    let totals = |b: &Ledger| {
        b.state.pay.total.map(|[usd, cad]| Wages {
            usd: usd as f64 / 100.,
            cad: cad as f64 / 100.,
        })
    };
    assert_eq!(
        totals(&branch),
        [
            Wages {
                usd: 3000.,
                cad: 4000.
            },
            Wages {
                usd: 1500.,
                cad: 2000.
            },
        ]
    );
    assert_eq!(
        totals(&book),
        [
            Wages {
                usd: 5000.,
                cad: 8000.
            },
            Wages {
                usd: 2250.,
                cad: 3500.
            },
        ]
    );
    assert_eq!(book.total(), 0.);
    assert!(branch.use_monthly_wages().is_err());
}

#[test]
fn monthly_wages_replace_the_annual_estimate_and_reset_at_the_year_boundary() {
    let mut o = opening(vec![]);
    o.wage_usd = 120_000.;
    o.working_months = 12;
    let mut facts = owner_opening(&[]);
    facts.wages_usd = [120_000., 0.];
    let mut book = Ledger::open_with_owners(&o, &rules(), &facts).unwrap();
    book.use_monthly_wages().unwrap();
    let mut annual = Ledger::open_with_owners(&o, &rules(), &facts).unwrap();
    let wages = Wages {
        usd: 20_000.,
        cad: 0.,
    };
    let off = Wages::default();
    book.state.tallies.gains[0] = [8_000_000, 0, 0];
    annual.state.tallies.gains = book.state.tallies.gains;
    assert_ne!(
        book.tax_on_gains_to_date(1.),
        annual.tax_on_gains_to_date(1.)
    );
    for month in 0..12 {
        let pay = if month % 2 == 0 { wages } else { off };
        book.record_wages(month, 1., Some([pay, off]));
        book.pass_at_death(month, 1.);
    }
    book.close_tax_year(11, 1., false);
    annual.close_tax_year(11, 1., false);
    assert_eq!(book.pending(), annual.pending());
    assert!(book.state.pay.on);
    assert_eq!(book.state.pay.total, [[0; 2]; 2]);
    assert!(ledger(vec![]).use_monthly_wages().is_err());
}

#[test]
fn a_final_wage_is_not_prorated_twice_when_the_filer_dies() {
    let o = opening(vec![]);
    let mut facts = owner_opening(&[]);
    facts.first_death = joint().first_death;
    let mut book = Ledger::open_with_owners(&o, &rules(), &facts).unwrap();
    book.use_monthly_wages().unwrap();
    for month in 0..6 {
        let mut pay = [Wages::default(); 2];
        if month == 1 {
            pay[0].cad = 8000.;
        }
        book.record_wages(month, 1., Some(pay));
        book.pass_at_death(month, 1.);
    }
    let f = &book.owners;
    assert_eq!(
        f.tax_wages(&book.state.pay, 0, false, f.died.map(|d| d.1), RATE as u64),
        (Decimal::from(8000), Decimal::from(8000))
    );
}

#[path = "annual.rs"]
mod annual;

#[path = "lean_examples.rs"]
mod lean_examples;

#[test]
fn rounding_a_shared_step_up_does_not_change_which_pool_is_sold() {
    use crate::realization::Inheritance;
    let mut stocks = Holdings::new(2, 0, &DEFAULT_SHARES);
    let date = Date::from_ymd(2026, 1, 1).unwrap();
    stocks.acquire(0, 0, date, 1., [0.2, 0.]).unwrap();
    stocks.acquire(0, 1, date, 2., [1.6, 4.]).unwrap();
    let step = [Some(Inheritance::new(RATE as u64, date)), None, None];
    stocks.pass(0, &step, false, quote_of(1.006), RATE as u64);
    // The first lot now carries $1.01, the second $2.01 for two units.
    // The identical quote leaves the second lot first in the sale order.
    let mut gains = [[0; 3]; 2];
    let mut sales = Default::default();
    stocks.sell_real(2.012, 1.006, 1., date, false, (&mut gains, &mut sales));
    // The sale is asked for in whole cents, 201 of them, so it takes 1.998
    // units, not 2: a cent on each side of the pooled loss, and the 0.002
    // units left carry a cent of Canadian cost.
    assert_eq!(sales[1], [[1, -198]]);
    assert_eq!(stocks.lot(0), (1., 1.01));
    assert_eq!(stocks.canadian_cost(1), 0.01);
}
