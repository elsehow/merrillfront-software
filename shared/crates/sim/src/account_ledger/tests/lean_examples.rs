//! The Lean specification's worked examples, run on the account ledger.
//!
//! Each test names the Lean file it takes its numbers from. The ledger keeps
//! amounts as floating-point dollars and has no whole share, so an amount the
//! spec gives in cents is compared in dollars. Every household is invented:
//! the spec's Ada and Ben.
use super::*;
use proptest::prelude::*;
use rust_decimal::Decimal;
use std::collections::BTreeSet;

fn ada_ben() -> [MemberId; 2] {
    joint().filers
}

/// Ownership of the taxable account's purchases and old lots by `holding`,
/// with no death scheduled.
fn owned_by(holding: TaxAttribution) -> Ownership {
    let [a, b] = ada_ben();
    Ownership {
        filers: [a, b],
        taxable: holding,
        first_death: None,
    }
}

/// Held jointly with right of survivorship, a quarter Ada's and three
/// quarters Ben's by what each furnished (`Household/Examples.lean`).
fn quarter_and_three_quarters() -> TaxAttribution {
    joint().taxable
}

fn ada_dies_in_month_five(elects_out_of_rollover: bool) -> Option<FirstDeath> {
    Some(FirstDeath {
        month: 5,
        died: ada_ben()[0],
        elects_out_of_rollover,
    })
}

// --- Attribution: Core/Shares ---------------------------------------------

/// A $30,000 account bought for nothing, from which $9,000 is sold: the gain
/// each owner is given, US long term and Canadian.
fn gain_of_a_sale(holding: TaxAttribution) -> [[f64; 3]; 2] {
    let o = opening(vec![lot(Asset::Stock, 30_000., 0., 0.)]);
    let mut book = attributed(&o, &rules(), &owned_by(holding)).unwrap();
    assert_eq!(book.spend(9_000., 1., 0).unwrap(), 0.);
    book.gains()
}

#[test]
fn a_split_account_divides_its_gain_by_the_shares() {
    // Core/Shares/Examples.lean: weights [25, 75] divide 9000 as [2250, 6750].
    let gains = gain_of_a_sale(quarter_and_three_quarters());
    assert_eq!(gains, [[0., 2_250., 2_250.], [0., 6_750., 6_750.]]);
}

#[test]
fn a_joint_account_divides_its_gain_equally() {
    // Core/Shares/Spec.lean: a jointly held account's equal weights divide
    // the $9,000 gain as $4,500 each.
    let [a, b] = ada_ben();
    let joint = TaxAttribution::joint_and_several(BTreeSet::from([a, b])).unwrap();
    let gains = gain_of_a_sale(joint);
    assert_eq!(gains, [[0., 4_500., 4_500.], [0., 4_500., 4_500.]]);
}

// --- Death: Simulator/Death ------------------------------------------------

#[test]
fn after_a_death_no_income_is_divided_to_the_dead_person() {
    // Simulator/Death/Examples.lean: before Ada's death, her part of $90.00
    // of the brokerage's income is $22.50 and Ben's $67.50; after it,
    // `(afterAda .brokerage).divide 9000 = [(.ben, 9000)]` and her part is 0.
    // Gains realized after the death are Ben's too.
    let mut paying = rules();
    paying.stock_payout_yield = 0.12;
    let o = opening(vec![lot(Asset::Stock, 9_000., 0., 0.)]);
    let facts = Ownership {
        first_death: ada_dies_in_month_five(false),
        ..owned_by(quarter_and_three_quarters())
    };
    let mut book = attributed(&o, &paying, &facts).unwrap();
    // A month's 1% payout on $9,000, with a return that keeps the balance.
    book.grow([0.01, 0.]);
    near(book.payouts()[0][0], 22.5);
    near(book.payouts()[1][0], 67.5);
    // The month's payout is cash, which spending takes first: $810 is sold.
    assert_eq!(book.spend(900., 1., 4).unwrap(), 0.);
    near(book.gains()[0][1], 810. / 4.);
    near(book.gains()[1][1], 810. * 3. / 4.);

    book.pass_at_death(5, 1.);
    // The death month's income, divided before the transfer, stays theirs.
    near(book.payouts()[0][0], 22.5);
    near(book.payouts()[1][0], 67.5);
    book.ledger.state.tallies.payouts = [[0; 2]; 2];
    book.grow([0.01, 0.]);
    assert_eq!(book.payouts()[0], [0., 0.]);
    // Ben's, all of it: 1% of the $8,190 of stock left.
    near(book.payouts()[1][0], 81.9);
    let before = book.gains()[0];
    assert_eq!(book.spend(900., 1., 6).unwrap(), 0.);
    assert_eq!(book.gains()[0], before);
    // The $81.90 of cash goes first, and the rest is raised in whole shares
    // of a dollar: 819 of them. Canada rolls Ada's shares over at their cost;
    // the US stepped half of each lot up, so only half the proceeds are a US
    // gain.
    near(book.gains()[1][2], 810. * 3. / 4. + 819.);
    near(book.gains()[1][1], 810. * 3. / 4. + 819. / 2.);
}

// --- Basis: Core/Books and Simulator/Death ----------------------------------

/// The step-up of each lot and the pooled Canadian cost, after Ada's death.
fn lots_after(book: &Ledger, sleeve: usize) -> Vec<(f64, f64)> {
    let holdings = &book.ledger.held.pair[sleeve];
    let mut lots: Vec<_> = (0..holdings.index.lots.len())
        .map(|i| holdings.lot(i))
        .collect();
    lots.sort_by(|a, b| a.0.total_cmp(&b.0));
    lots
}

#[test]
fn a_spousal_death_steps_up_the_us_basis_and_carries_the_canadian_cost_over() {
    // Core/Books/Examples.lean, "A death": Ada's shares pass to Ben, the US
    // gives them their value (a +100 and a -100 step) and Canada carries
    // their cost into Ben's pool; Simulator/Death/Examples.lean: nothing is
    // realized. Two lots of Ada's: 900 of value for 600 (a gain) and 1,800
    // for 2,400 (a loss, stepped down). Ben's own lot of 1,000 for 800 is his.
    let o = opening(vec![
        lot(Asset::Stock, 900., 600., 600.),
        lot(Asset::Stock, 1_800., 2_400., 2_400.),
        bens(lot(Asset::Stock, 1_000., 800., 800.)),
    ]);
    let mut facts = owner_opening();
    facts.first_death = ada_dies_in_month_five(false);
    let mut book = configured(&o, &rules(), &facts).unwrap();
    assert_eq!(book.ledger.held.pair[STOCK].canadian_cost(0), 3_000.);
    book.pass_at_death(5, 1.);
    // Each lot of Ada's is now worth its value as its US basis; Ben's own is
    // as it was.
    assert_eq!(
        lots_after(&book, STOCK),
        [(900., 900.), (1_000., 800.), (1_800., 1_800.)]
    );
    // Canada's cost carries over: Ben's pool is his 800 and her 3,000.
    assert_eq!(book.ledger.held.pair[STOCK].canadian_cost(0), 0.);
    assert_eq!(book.ledger.held.pair[STOCK].canadian_cost(1), 3_800.);
    assert_eq!(book.gains(), [[0.; 3]; 2]);
    assert_eq!(book.total(), 3_700.);
}

/// The brokerage of Simulator/Death/Examples.lean's `stocked`: a block of the
/// index fund (10 shares worth 900, US basis 600, Canadian cost 800) and of
/// the bond fund (20 shares worth 1,500, 1,000 and 1,300), held by Ada and Ben
/// a quarter and three quarters, run on the stock and bond sleeves.
fn stocked_brokerage(elects_out_of_rollover: bool) -> Ledger {
    let o = opening(vec![
        lot(Asset::Stock, 900., 600., 800.),
        lot(Asset::Bond, 1_500., 1_000., 1_300.),
    ]);
    let facts = Ownership {
        first_death: ada_dies_in_month_five(elects_out_of_rollover),
        ..owned_by(quarter_and_three_quarters())
    };
    let mut book = attributed(&o, &rules(), &facts).unwrap();
    book.pass_at_death(5, 1.);
    book
}

#[test]
fn ada_dies_and_ben_takes_half_the_us_basis_up_and_ada_s_canadian_cost_over() {
    // Simulator/Death/Examples.lean, "Two US citizens resident in Canada":
    // the US steps up half of each block's gain, 150 and 250, and realizes
    // nothing; Ben's US basis is 300 + 450 and 500 + 750, and his Canadian
    // pools hold 800 and 1,300.
    let book = stocked_brokerage(false);
    assert_eq!(lots_after(&book, STOCK), [(900., 750.)]);
    assert_eq!(lots_after(&book, BOND), [(1_500., 1_250.)]);
    assert_eq!(book.ledger.held.pair[STOCK].canadian_cost(1), 800.);
    assert_eq!(book.ledger.held.pair[BOND].canadian_cost(1), 1_300.);
    assert_eq!(book.ledger.held.pair[STOCK].canadian_cost(0), 0.);
    assert_eq!(book.gains(), [[0.; 3]; 2]);
}

#[test]
fn a_rollover_elected_out_deems_ada_s_shares_sold_at_their_value() {
    // Simulator/Death/Examples.lean, "A spouse not resident in Canada" (the
    // same for `adaElectsOut`): Ada's shares are deemed sold at their value,
    // her 5 of the bond fund for 375 against their 325 cost, a Canadian gain
    // of 50. The spec counts whole shares, so her quarter of the 10 index
    // shares is 2, sold for 180 against 160, a gain of 20. The ledger has no
    // whole share: her quarter is 2.5, sold for 225 against 200, a gain of 25
    // (as Simulator/Step/Examples.lean's half-share sale moves who realizes
    // what). The US does as when it rolls over.
    let book = stocked_brokerage(true);
    near(book.gains()[0][2], 25. + 50.);
    assert_eq!(book.gains()[1], [0.; 3]);
    assert_eq!(book.gains()[0][0] + book.gains()[0][1], 0.);
    assert_eq!(lots_after(&book, STOCK)[0].1, 750.);
}

#[test]
fn a_last_death_realizes_value_less_canadian_cost() {
    // Simulator/Death/Examples.lean, "A death with no spouse": Canada deems
    // each block sold, realizing 100 on the index pool (900 against 800) and
    // 200 on the bond pool (1,500 against 1,300); the US steps the lots up
    // and realizes nothing. The estate shows only the tax: it is what the
    // same Canadian gain, 300, costs when lots whose US basis is already
    // their value are sold instead. Every amount is 1,000 times the spec's,
    // so that the gain is above the standard deduction and owes tax.
    let k = 1_000.;
    let lots = |index_basis: f64, bond_basis: f64| {
        vec![
            lot(Asset::Stock, 900. * k, index_basis * k, 800. * k),
            lot(Asset::Bond, 1_500. * k, bond_basis * k, 1_300. * k),
        ]
    };
    // The spec's US bases, 600 and 1,000: the US gains of 300 and 500 are
    // stepped up, not taxed.
    let mut deemed = ledger(lots(600., 1_000.));
    let estate = deemed.close_tax_year(11, 1., true);
    let mut sold = ledger(lots(900., 1_500.));
    assert_eq!(sold.spend(2_400. * k, 1., 0).unwrap(), 0.);
    near(sold.gains()[0][2], (100. + 200.) * k);
    near(sold.gains()[0][0] + sold.gains()[0][1], 0.);
    sold.close_tax_year(11, 1., false);
    assert!(sold.pending() > 0.);
    near(estate, 2_400. * k - sold.pending());

    // A block worth less than its cost, and a pool of two blocks, realize a
    // loss: nothing is owed (the "Two blocks of one fund" example: 20 shares
    // for 2,000, worth 1,800).
    let mut loss = ledger(vec![
        lot(Asset::Stock, 900., 800., 800.),
        lot(Asset::Stock, 900., 1_200., 1_200.),
    ]);
    near(loss.close_tax_year(11, 1., true), 1_800.);
}

#[test]
fn opening_cash_beside_a_lot_stays_cash_with_its_amount_as_basis() {
    // Core/Books/Spec.lean and Simulator/Death/Spec.lean: cash is held as
    // cash, and a lot worth its basis realizes nothing at the last death.
    // A lot of 9,000 bought for 9,000 and 9,000 of cash beside it.
    let with_cash = ledger(vec![
        lot(Asset::Stock, 9_000., 9_000., 9_000.),
        held(0, Asset::Cash, 9_000.),
    ]);
    assert_eq!(with_cash.total(), 18_000.);
    assert_eq!(with_cash.balances()[0][CASH], 9_000.);
    // The cash is no lot, and no sleeve holds a share of it.
    assert!(with_cash.ledger.held.pair[BOND].index.lots.is_empty());
    assert_eq!(with_cash.ledger.held.pair[STOCK].index.lots.len(), 1);
    assert_eq!(with_cash.tax_on_gains_to_date(1.), 0.);
    let mut last = with_cash.clone();
    near(last.close_tax_year(11, 1., true), 18_000.);
    assert_eq!(last.pending(), 0.);
    assert_eq!(last.gains(), [[0.; 3]; 2]);

    // Beside a lot with a gain it adds nothing to what is deferred (the
    // amounts are 100 times as large, to be above the standard deduction).
    let gain = |cash: f64| {
        ledger(vec![
            lot(Asset::Stock, 900_000., 600_000., 600_000.),
            held(0, Asset::Cash, cash),
        ])
        .deferred_gain_tax(0, 1., 1)
    };
    assert!(gain(0.) > 0.);
    assert_eq!(gain(900_000.), gain(0.));
}

// --- The tax year of a date: Law/TaxYear and Simulator/Register ------------

/// 10 shares bought on January 5, 2026 for $1,000 and now worth $1,400, the
/// ledger's first month January 2026. `k` multiplies every amount.
fn bought_in_january(k: f64) -> Ledger {
    let mut o = opening(vec![lot(Asset::Stock, 1_400. * k, 1_000. * k, 1_000. * k)]);
    o.start = YearMonth::new(2026, 1).unwrap();
    o.lots[0].acquired = Date::from_ymd(2026, 1, 5).unwrap();
    household(&o, &rules()).unwrap()
}

#[test]
fn a_gain_counts_in_the_tax_year_of_its_date() {
    // Simulator/Register/Examples.lean (Law/TaxYear.lean): sold on December
    // 31, 2026, the $400 gain counts in 2026 in both countries and not in
    // 2027; sold on January 1, 2027, in 2027 and not in 2026. The ledger's
    // unit is the month: December 2026 is month 11, January 2027 month 12.
    // A gain of $400 owes no tax, so the tax is read at 1,000 times the
    // spec's amounts.
    for k in [1., 1_000.] {
        let mut december = bought_in_january(k);
        assert!(december.closes_tax_year(11) && !december.closes_tax_year(12));
        assert_eq!(december.spend(1_400. * k, 1., 11).unwrap(), 0.);
        near(december.gains()[0][0], 400. * k);
        near(december.gains()[0][2], 400. * k);
        let quote = december.tax_on_gains_to_date(1.);
        december.close_tax_year(11, 1., false);
        assert_eq!(december.pending(), quote);
        assert_eq!(december.gains(), [[0.; 3]; 2]);
        // 2027 has nothing to tax.
        december.set_pending(0.);
        december.close_tax_year(23, 1., false);
        assert_eq!(december.pending(), 0.);

        let mut january = bought_in_january(k);
        // 2026 closes with nothing realized.
        january.close_tax_year(11, 1., false);
        assert_eq!(january.pending(), 0.);
        assert_eq!(january.spend(1_400. * k, 1., 12).unwrap(), 0.);
        near(january.gains()[0][0], 400. * k);
        near(january.gains()[0][2], 400. * k);
        january.close_tax_year(23, 1., false);
        assert_eq!(january.pending(), quote);
        assert_eq!(quote > 0., k > 1.);
    }
}

// --- Step: Simulator/Step/Examples.lean -------------------------------------

#[test]
fn fractional_shares_allocate_the_december_sale_in_quarters() {
    // Simulator/Step/Examples.lean, "Rust can sell half a share": November's
    // purchase of $2,000 of the index fund, a quarter Ada's and three
    // quarters Ben's (the brokerage held that way), and December's sale of
    // half of it a fifth lower: Ada sells 2½ shares and Ben 7½, realizing
    // losses of $50 and $150 in both countries. The ledger's share is a
    // dollar of cost (one of the spec's $100 shares is 100 units): Ada keeps
    // 2.5 shares costing 250 and Ben 7.5 costing 750.
    let mut o = opening(vec![held(0, Asset::Cash, 2_000.)]);
    o.start = YearMonth::new(2026, 11).unwrap();
    // The band's destinations are its target, so a review trades to it.
    let mut rules = rules();
    rules.rebalancing_rule.invest_cash = true;
    let target = rules.rebalancing_rule.target;
    rules.rebalancing_rule.band.lower_destination = target;
    rules.rebalancing_rule.band.upper_destination = target;
    let facts = owned_by(quarter_and_three_quarters());
    let mut book = attributed(&o, &rules, &facts).unwrap();
    let review = |book: &mut Ledger, month: usize, target: f64| {
        book.order(month, 1., target, Decimal::ZERO, true).unwrap();
        assert!(book.rule_month.refusal.is_none(), "{:?}", book.rule_month);
    };
    // The review buys all stocks in November.
    review(&mut book, 0, 1.);
    assert_eq!(book.ledger.held.pair[STOCK].owned_units(0), 500.);
    assert_eq!(book.ledger.held.pair[STOCK].owned_units(1), 1_500.);
    // Shares fall to $80.00, and in January half is sold to raise $800: in a
    // month that is not a review, past the thirty days after the purchase,
    // the gate does not hold the loss back. (A review, which can buy the
    // stock fund, would.)
    book.grow([-0.2, 0.]);
    book.grow([0., 0.]);
    book.order(2, 1., 0.5, Decimal::from(800), false).unwrap();
    assert!(book.rule_month.refusal.is_none(), "{:?}", book.rule_month);
    for (person, shares, cost) in [(0, 2.5, 250.), (1, 7.5, 750.)] {
        near(
            book.ledger.held.pair[STOCK].owned_units(person) / 100.,
            shares,
        );
        near(book.ledger.held.pair[STOCK].canadian_cost(person), cost);
    }
    near(book.gains()[0][0], -50.);
    near(book.gains()[1][0], -150.);
    near(book.gains()[0][2], -50.);
    near(book.gains()[1][2], -150.);
}

// --- Funding: Simulator/Funding ---------------------------------------------

/// A household whose accounts hold only cash, as the spec's `fund` has them:
/// the first is the taxable account and each holds its amount, drawn in the
/// given order. The others are Roth accounts: the month's payment takes cash
/// from no pretax account (the specification's `step_plans`), which gives its
/// cash only by a withdrawal in the month's order.
fn cash_household(held_cash: &[f64], order: &[usize]) -> Ledger {
    let treatments: Vec<_> = (0..held_cash.len())
        .map(|i| match i {
            0 => Treatment::Taxable,
            _ => Treatment::Roth,
        })
        .collect();
    let mut o = opening(
        held_cash
            .iter()
            .enumerate()
            .map(|(i, &v)| held(i, Asset::Cash, v))
            .collect(),
    );
    o.account_names = (0..held_cash.len())
        .map(|i| {
            if i == 0 {
                "taxable".into()
            } else {
                format!("account {i}")
            }
        })
        .collect();
    o.account_funds = (0..held_cash.len())
        .map(|i| (i > 0).then(|| [format!("STOCK {i}"), format!("BOND {i}")]))
        .collect();
    o.accounts = treatments;
    o.balances.truncate(held_cash.len());
    o.account_plans = vec![None; held_cash.len()];
    let mut rules = rules();
    rules.rebalancing_rule.cash_order = order.iter().map(|&a| o.account_names[a].clone()).collect();
    rules.rebalancing_rule.sheltered.buy_stock_order.clear();
    rules.rebalancing_rule.sheltered.sell_stock_order.clear();
    rules.pretax_withdrawal_tax_rate = 0.;
    household(&o, &rules).unwrap()
}

fn cash_of(book: &Ledger) -> Vec<f64> {
    book.balances().iter().map(|row| row[CASH]).collect()
}

fn spent(paid: &Paid) -> f64 {
    paid.essential + paid.flexible + paid.extra
}

#[test]
fn the_split_spending_the_accounts_cannot_pay_is_spent_less() {
    // Simulator/Funding/Examples.lean, "More than the listed accounts
    // hold": the household consumes what the accounts hold, is not refused,
    // and the rest is left unpaid. $3,000 is due from accounts holding
    // $1,000 each: each gives its $1,000 and $1,000 is unpaid. (Ledger:
    // the unpaid is due less `Paid`'s amounts; `unfunded` is the tax bill.)
    let mut book = cash_household(&[1_000., 1_000.], &[0, 1]);
    let paid = book.pay(0, 0., 3_000., 0., 0.).unwrap();
    assert_eq!(cash_of(&book), [0., 0.]);
    assert_eq!(paid.essential, 2_000.);
    assert_eq!(3_000. - spent(&paid), 1_000.);
    assert_eq!(paid.unfunded, 0.);

    // The spec's own household: checking $600, brokerage $3,000 and the RRSP
    // $1,000, a $5,000 tax bill drawn in that order: every account is
    // emptied and $400 is left unpaid. (The ledger cannot reserve an
    // account, so the spending example, which leaves the RRSP, has no
    // counterpart.)
    let mut book = cash_household(&[600., 3_000., 1_000.], &[0, 1, 2]);
    let paid = book.pay(0, 0., 5_000., 0., 0.).unwrap();
    assert_eq!(cash_of(&book), [0., 0., 0.]);
    assert_eq!(5_000. - spent(&paid), 400.);
}

#[test]
fn what_is_unpaid_comes_off_flexible_before_essential() {
    // Simulator/Step/Spec.lean (`spend`): what is paid goes to essentials
    // first, then flexible spending. $1,500 essential and $1,500 flexible
    // are due and the account holds $2,000: $1,500 and $500 are paid. The
    // ledger then pays extra spending last.
    let mut book = cash_household(&[2_000.], &[0]);
    let paid = book.pay(0, 0., 1_500., 1_500., 0.).unwrap();
    assert_eq!(
        (paid.essential, paid.flexible, paid.extra),
        (1_500., 500., 0.)
    );
    assert_eq!(cash_of(&book), [0.]);
    let mut book = cash_household(&[2_000.], &[0]);
    let paid = book.pay(0, 0., 1_500., 400., 400.).unwrap();
    assert_eq!(
        (paid.essential, paid.flexible, paid.extra),
        (1_500., 400., 100.)
    );
    // Not enough for essentials: nothing else is paid.
    let mut book = cash_household(&[1_000.], &[0]);
    let paid = book.pay(0, 0., 1_500., 400., 400.).unwrap();
    assert_eq!(
        (paid.essential, paid.flexible, paid.extra),
        (1_000., 0., 0.)
    );
}

/// Each case: the cash held, the amount due and the pay that comes in.
const EXACT_FITS: [(&[f64], f64, f64); 3] = [
    (&[18.13], 18.46, 0.33),
    (&[3.56, 7.14], 10.70, 0.),
    (&[7.14, 3.56], 10.70, 0.),
];

#[test]
fn spending_exactly_what_the_household_holds_leaves_nothing_unpaid() {
    // Simulator/Funding/Examples.lean: exactly what the accounts hold is
    // paid in full (`(fund .. 360000).2 = 0`). $18.46 is due, $0.33 of pay
    // comes in and one account holds $18.13; or $10.70 is due, with no pay,
    // from $3.56 and $7.14. In floating-point dollars 18.13 + 0.33 is not
    // 18.46, so the fit is to a billionth of a dollar.
    for (accounts, due, pay) in EXACT_FITS {
        let order: Vec<_> = (0..accounts.len()).collect();
        let mut book = cash_household(accounts, &order);
        let paid = book.pay(0, pay, due, 0., 0.).unwrap();
        assert_eq!(paid.unfunded, 0., "{accounts:?}");
        assert!((due - spent(&paid)).abs() < 1e-9, "{accounts:?}");
        assert!(cash_of(&book).iter().all(|c| c.abs() < 1e-9));
    }
}

#[test]
fn with_pay_the_accounts_pay_the_rest_in_order() {
    // Simulator/Funding/Spec.lean (`fund`): pay first, then the accounts in
    // the declared order. $3,000 is due, $1,500 comes in as pay, cash holds
    // $2,000 and a Roth account $5,000: cash gives $1,500, the Roth account
    // nothing, and nothing is unpaid.
    let mut book = cash_household(&[2_000., 5_000.], &[0, 1]);
    let paid = book.pay(0, 1_500., 3_000., 0., 0.).unwrap();
    assert_eq!(cash_of(&book), [500., 5_000.]);
    assert_eq!(paid.essential, 3_000.);
    assert_eq!(paid.unfunded, 0.);
}

/// `fund`, transcribed from Simulator/Funding/Spec.lean: each account in turn
/// gives all its cash or what is still due, whichever is less. Cents. Gives
/// what each gave, and what is left unpaid.
fn spec_fund(cash: &[u64], order: &[usize], due: u64) -> (Vec<u64>, u64) {
    let mut gave = vec![0; cash.len()];
    let mut due = due;
    for &account in order {
        gave[account] = due.min(cash[account]);
        due -= gave[account];
    }
    (gave, due)
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    /// The ledger funds as `fund` does, with pay as the first source: accounts
    /// are drawn in the declared order, none is overdrawn, what is paid and
    /// what is unpaid add up to what was due, and essential spending is paid
    /// before flexible before extra.
    #[test]
    fn funding_follows_the_specifications_fund(
        (cash, order, due, income) in (1usize..=4).prop_flat_map(|n| (
            prop::collection::vec(0u64..200_000, n),
            Just((0..n).collect::<Vec<usize>>()).prop_shuffle(),
            prop::collection::vec(0u64..300_000, 3),
            0u64..900_000,
        )),
    ) {
        let dollars = |cents: u64| cents as f64 / 100.;
        let total_due: u64 = due.iter().sum();
        // Pay beyond what is due would be banked, which `fund` has no
        // account for.
        let income = income.min(total_due);
        let mut book = cash_household(&cash.iter().map(|&c| dollars(c)).collect::<Vec<_>>(), &order);
        let paid = book.pay(0, dollars(income), dollars(due[0]), dollars(due[1]), dollars(due[2])).unwrap();
        let (gave, unpaid) = spec_fund(&cash, &order, total_due - income);
        let after = cash_of(&book);
        for (account, &held) in cash.iter().enumerate() {
            prop_assert!(after[account] >= -1e-9, "overdrawn: {after:?}");
            prop_assert!((after[account] - dollars(held - gave[account])).abs() < 1e-6, "{after:?} against {gave:?}");
        }
        prop_assert!((spent(&paid) - dollars(total_due - unpaid)).abs() < 1e-6);
        prop_assert!(paid.unfunded.abs() < 1e-9);
        // Essential first, then flexible, then extra.
        let mut left = total_due - unpaid;
        for (got, owed) in [paid.essential, paid.flexible, paid.extra].into_iter().zip(&due) {
            let take = left.min(*owed);
            prop_assert!((got - dollars(take)).abs() < 1e-6);
            left -= take;
        }
    }
}
