//! What the household counts as its own does not depend on when its tax is
//! assessed or paid: `resources` is net of the tax on the year so far from
//! the month of a withdrawal or a sale, the December close and February's
//! assessment move that tax without changing it, and a refund is counted
//! when its cash arrives. Every figure is invented; nothing grows, inflates
//! or pays out, so only the tax moves the figures.

use super::*;

/// A month with nothing spent, earned or grown, the year closed in December.
fn quiet_month(l: &mut Ledger, month: usize) {
    l.pay(month, 0., 0., 0., 0.).unwrap();
    l.grow([0.; 2]);
    if l.closes_tax_year(month) {
        l.close_tax_year(month, 1., false);
    }
}

/// The household's resources after each month from February 2030 through
/// April 2031, the first figure right after February's order, with the plan
/// of kind `plan` holding $500,000 of cash and February's order raising
/// `net` dollars of spending from it, which is not spent.
fn after_a_withdrawal(plan: Plan, net: f64) -> (Ledger, Vec<f64>) {
    let o = Opening {
        account_plans: vec![None, Some(plan), None],
        ..opening(vec![held(1, Asset::Cash, 500_000.)])
    };
    let mut l = household(&o, &rules()).unwrap();
    raise(&mut l, 1, [net, 0., 0.], 0.);
    let mut seen = vec![l.resources()];
    for month in 1..16 {
        quiet_month(&mut l, month);
        seen.push(l.resources());
    }
    (l, seen)
}

#[test]
fn the_same_gross_leaves_the_same_resources_whatever_its_plan_withholds() {
    // $400,000 drawn in February from an IRA, which withholds a tenth, or a
    // 401(k), which withholds a fifth, toward the US; or an RRSP of a payee
    // outside Canada, which withholds 30 percent toward Canada. Each raises
    // the spending its net meets, so each draws the same gross.
    let gross = 400_000.;
    let lives = [
        (Plan::Ira, 0.1),
        (Plan::Elective, 0.2),
        (Plan::RrspOutside, 0.3),
    ]
    .map(|(plan, rate)| {
        let (l, seen) = after_a_withdrawal(plan, gross * (1. - rate));
        assert!((l.pretax_withdrawal_tax - gross * rate).abs() < 1e-6);
        (l, seen)
    });
    // The year's tax is more than any plan withholds, so each owes a
    // balance in April, above the instalments toward the next year that its
    // return makes (Canada's in March, the US's in April).
    let tax = lives[0].0.assessed_tax;
    let next = |l: &Ledger| l.state.owing.this.demanded.map(|c| c as f64 / 100.);
    for (l, _) in &lives {
        assert_eq!(l.assessed_tax, tax);
        let [us, canada] = next(l);
        let balance = tax - l.pretax_withdrawal_tax;
        assert!(balance > us + canada, "{balance} {us} {canada}");
    }
    // Right after the withdrawal, through the December close, February's
    // assessment and March's instalment, the three households count the same
    // resources: what was withheld is the tax prepaid. They differ only by
    // the floating-point conversions of the same cents.
    let (_, first) = &lives[0];
    for (_, seen) in &lives[1..] {
        for (month, (a, b)) in first.iter().zip(seen).enumerate().take(15) {
            assert!((a - b).abs() < 1e-6, "month {month}: {a} {b}");
        }
    }
    // What each counts is the plan's cash left after the planning estimate
    // of its tax, a quarter, and the withdrawal after its whole tax; after
    // April's settlement, less what it paid toward the next year, which has
    // no tax so far. The two US plans are asked the same instalments; the
    // RRSP's household, whose Canadian tax was withheld, is not asked
    // Canada's, so it is not short of them in April.
    let plan_left = 0.75 * (500_000. - gross);
    for (l, seen) in &lives {
        let [us, canada] = next(l);
        for (month, resources) in seen.iter().enumerate() {
            let paid = if month == 15 { us + canada } else { 0. };
            let expected = plan_left + gross - tax - paid;
            assert!((resources - expected).abs() < 1e-6, "{month}: {resources}");
        }
    }
    assert_eq!(next(&lives[0].0), next(&lives[1].0));
    let [_, canada] = next(&lives[2].0);
    assert!(next(&lives[0].0)[1] > 0. && canada == 0.);
}

#[test]
fn a_sale_counts_its_tax_in_its_month_and_the_close_leaves_the_resources() {
    // $300,000 of stock bought for $100,000; in March the order raises
    // $200,000 of it for spending that is not spent.
    let mut l = ledger(vec![lot(Asset::Stock, 300_000., 100_000., 100_000.)]);
    for month in 0..2 {
        quiet_month(&mut l, month);
    }
    assert!((l.resources() - 300_000.).abs() < 1e-6);
    raise(&mut l, 2, [200_000., 0., 0.], 0.);
    let tax = l.tax_on_gains_to_date(1.);
    assert!(tax > 10_000.);
    // The sale changes stock into cash: what it lowers the resources by is
    // its tax, to a cent of each country's rounding (the year has no other
    // income, so its tax is the tax its gains add).
    let after = l.resources();
    assert!((300_000. - tax - after).abs() < 0.02, "{after}");
    assert!((l.pending() - (300_000. - after)).abs() < 1e-6);
    // Nothing changes it through the December close, January's turn and
    // February's assessment: the close moves the year's tax from the year so
    // far to the closed year's balance, to the cent.
    let mut pending = vec![];
    for month in 2..14 {
        quiet_month(&mut l, month);
        assert_eq!(l.resources(), after, "month {month}");
        pending.push(l.pending());
    }
    assert!(pending.iter().all(|p| *p == pending[0]));
    assert_eq!(l.realized_gain_tax, tax);
    // Canada's March instalment toward the next year is a prepayment of it:
    // it lowers the cash and what is pending alike.
    quiet_month(&mut l, 14);
    let canada = l.state.owing.this.demanded[books::paying::CANADA] as f64 / 100.;
    assert!(canada > 0.);
    assert!((l.resources() - after).abs() < 1e-6);
    assert!((l.pending() - (pending[0] - canada)).abs() < 1e-6);
    // April pays the balance and the US's instalment; the instalments, paid
    // toward a year with no tax so far, are counted when they come back.
    quiet_month(&mut l, 15);
    let paid = l.state.owing.this.demanded.iter().sum::<u64>() as f64 / 100.;
    assert!((l.resources() - (after - paid)).abs() < 1e-6);
    assert_eq!(l.resources(), l.available());
}

#[test]
fn an_over_withheld_years_refund_is_counted_when_its_cash_arrives() {
    // $20,000 drawn in February from an RRSP of a payee outside Canada, which
    // withholds 30 percent toward Canada: more than the year's tax.
    let gross = 20_000.;
    let (l, seen) = after_a_withdrawal(Plan::RrspOutside, gross * 0.7);
    let withheld = l.pretax_withdrawal_tax;
    assert!((withheld - 6_000.).abs() < 1e-6);
    let refund = withheld - l.assessed_tax;
    assert!(refund > 1_000., "{refund}");
    // Until April the refund is not counted: the household counts its cash
    // and its plan's after the planning estimate; in April, when the
    // balance falls due, the refund is paid into its cash and counted.
    let before = 0.75 * (500_000. - gross) + gross - withheld;
    for (month, resources) in seen.iter().enumerate() {
        let expected = if month == 15 { before + refund } else { before };
        assert!((resources - expected).abs() < 1e-6, "{month}: {resources}");
    }
    assert!(l.state.owing.this.demanded == [0; 2]);
    assert!((l.total() - (500_000. - withheld + refund)).abs() < 1e-6);
}
