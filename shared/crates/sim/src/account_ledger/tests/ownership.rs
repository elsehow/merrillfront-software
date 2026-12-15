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

#[test]
fn the_us_counts_half_but_canada_counts_the_quarter_contributed() {
    // The shares from spec_death_rules. The US steps up half the remaining
    // gain. Canada either rolls the cost or deems one quarter sold at spot.
    for elects_out in [false, true] {
        let mut f = joint();
        f.first_death.as_mut().unwrap().elects_out_of_rollover = elects_out;
        let o = opening(vec![lot(Asset::Stock, 1_000_000., 200_000., 400_000.)]);
        let mut book = Ledger::open_attributed(&o, &rules(), &f).unwrap();
        book.pass_at_death(4, 0.5);
        assert_eq!(book.books[0].lots[0].us, 0.2);
        book.pass_at_death(5, 0.5);
        assert!((book.books[0].lots[0].us - 0.6).abs() < 1e-10);
        let deemed = if elects_out { 400_000. } else { 0. };
        assert_eq!(book.books[0].canadian_cost(), 400_000. + deemed);
        assert_eq!(book.total(), 1_000_000.);
        book.close_tax_year(11, 0.5, false);
        assert_eq!(book.pending > 0., elects_out);
        book.cashflow(1_000_000., 0.5, 12);
        assert!((book.gains[1] - 400_000.).abs() < 1e-6);
        assert_eq!(book.gains[2], 1_600_000. - deemed);
    }
}

#[test]
fn named_sole_owner_agrees_with_single_holder_before_death_and_survivor_after() {
    let mut f = joint();
    f.taxable = TaxAttribution::SoleOwner(f.filers[0]);
    let mut o = opening(vec![lot(Asset::Stock, 1_000_000., 200_000., 400_000.)]);
    o.wage_usd = 90_000.;
    o.wage_cad = o.wage_usd;
    o.working_months = 36;
    let mut book = Ledger::open_attributed(&o, &rules(), &f).unwrap();
    let mut original = Ledger::open(&o, &rules()).unwrap();
    for b in [&mut book, &mut original] {
        b.cashflow(400_000., 1., 0);
        b.payouts = [4000., 3000.];
    }
    assert_eq!(
        book.tax_on_gains_to_date(1.),
        original.tax_on_gains_to_date(1.)
    );
    assert_eq!(
        book.deferred_gain_tax(3, 1., 2),
        original.deferred_gain_tax(3, 1., 2)
    );
    book.pass_at_death(5, 1.);
    book.close_tax_year(11, 1., false);
    original.close_tax_year(11, 1., false);
    assert_eq!(book.pending, original.pending);

    // All remaining lots pass at market in the US. Canada rolls over.
    let mut single = opening(vec![lot(Asset::Stock, 600_000., 600_000., 240_000.)]);
    single.us_filing_status = FilingStatus::Single;
    single.dates_of_birth.remove(0);
    let mut survivor = Ledger::open(&single, &rules()).unwrap();
    book.pending = 0.;
    for b in [&mut book, &mut survivor] {
        b.cashflow(500_000., 1., 12);
        let quote = b.tax_on_gains_to_date(1.);
        b.close_tax_year(23, 1., false);
        assert_eq!(quote, b.pending);
    }
    assert!(survivor.pending > 0.);
    assert_eq!(book.pending, survivor.pending);
}

#[test]
fn only_survivor_losses_remain_after_the_final_joint_return() {
    let f = joint();
    let o = opening(vec![lot(Asset::Stock, 500_000., 500_000., 1_500_000.)]);
    let mut book = Ledger::open_attributed(&o, &rules(), &f).unwrap();
    book.cashflow(200_000., 1., 0);
    book.pass_at_death(5, 1.);
    book.cashflow(100_000., 1., 8);
    book.close_tax_year(11, 1., false);
    // Survivor contributed 75% before death and owns 100% after.
    // 0.5 * (0.75 * 400k + 200k) = 250k of Canadian net losses.
    assert_eq!(book.banks, [[0.; 3], [0., 0., 250_000.]]);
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
