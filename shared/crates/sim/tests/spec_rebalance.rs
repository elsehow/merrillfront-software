//! Are the simulator's rebalancing trades a basket `shared/spec` accepts?
//!
//! `Merrillfront/Simulator/Step/Rebalance.lean` checks the trades in
//! execution order (`rebalance_iff`). Here all trades are permitted and
//! there is no transfer or fee. The books must accept the sales and then
//! the purchases, using only opening cash and proceeds from those sales.
//! The dated tests in `spec_step` also exercise refusal and rollback.
//!
//! The simulator rebalances one account at a time. `plan_rebalance` reads the
//! account's two sleeves, stocks and bonds, and returns how much of one to sell
//! and how much of the other to buy. The runner calls it with no withdrawal,
//! since spending follows the opening basket. A sleeve is
//! dollars, not lots, so here each sleeve is one lot whose shares are cents at a
//! cent a share, and the account holds no cash beside them. The plan's dollars
//! are rounded to the nearest cent. A sale that is within its sleeve in dollars
//! is still within it in cents, because both are rounded the same way, so the
//! sales are also checked in dollars, before rounding.
//!
//! Each basket is run through the books proved in `shared/spec/rust`, one
//! owner's account in one country that keeps cost by lot. Every input is
//! invented.

use books::{Books, Part};
use proptest::prelude::*;
use sim::rebalance::{RebalancePlan, plan_rebalance};

/// The account's stock sleeve is its slot 0 and its bond sleeve its slot 1.
const EQUITY: usize = 0;
const BOND: usize = 1;

/// A basket in one account: sales as a slot and a number of shares, each sold
/// for a cent a share, and purchases as a number of shares, each bought for a
/// cent a share.
struct Basket {
    sales: Vec<(usize, u64)>,
    purchases: Vec<u64>,
}

fn cents(dollars: f64) -> u64 {
    assert!(dollars.is_finite() && dollars >= 0.0, "{dollars} dollars");
    (dollars * 100.0).round() as u64
}

fn dollars(cents: u64) -> f64 {
    cents as f64 / 100.0
}

/// The plan as a basket. A trade that rounds to no cents is no trade: the spec
/// has no sale or purchase of no shares.
fn basket(plan: &RebalancePlan) -> Basket {
    let sales = [(EQUITY, plan.equity_sell), (BOND, plan.bond_sell)]
        .into_iter()
        .map(|(slot, sold)| (slot, cents(sold)))
        .filter(|&(_, shares)| shares > 0)
        .collect();
    let purchases = [plan.equity_buy, plan.bond_buy]
        .into_iter()
        .map(cents)
        .filter(|&shares| shares > 0)
        .collect();
    Basket { sales, purchases }
}

/// The account as the proved books hold it: its cash and its two sleeves,
/// each a lot unless it is empty. The lots' basis does not affect what is
/// accepted, so each is given half its value. An empty sleeve keeps its slot,
/// holding nothing: a share received and sold for nothing, which leaves the
/// cash as it was.
fn account(cash: u64, equity: u64, bond: u64) -> Books {
    let mut books = Books::new(1);
    let account = books.open_account(
        vec![false],
        vec![Part {
            person: 0,
            shares: 1,
        }],
    );
    books.deposit(account, cash);
    for (slot, shares) in [(EQUITY, equity), (BOND, bond)] {
        let held = shares.max(1);
        assert!(books.acquire(account, slot, 0, held, 0, &vec![held / 2]));
        if shares == 0 {
            let sold = books
                .sell(account, slot, held, 0)
                .expect("a sale of what it holds");
            assert_eq!(sold.costs[0][0].shares, 0);
        }
    }
    books
}

/// Run the basket through the proved books: every sale, then every purchase.
/// `None` if they refuse any of them.
fn run(mut books: Books, basket: &Basket) -> Option<Books> {
    for &(slot, shares) in &basket.sales {
        books.sell(0, slot, shares, shares)?;
    }
    for &shares in &basket.purchases {
        if !books.acquire(0, 0, 0, shares, shares, &vec![shares]) {
            return None;
        }
    }
    Some(books)
}

/// What the spec says about the plan for an account holding `equity` and
/// `bond` cents in its sleeves and no cash: the basket must be accepted, and
/// leave the account's cash where it was, because the sleeves hold no cash.
fn check(equity: u64, bond: u64, plan: &RebalancePlan) -> Result<(), String> {
    let RebalancePlan {
        equity_sell,
        bond_sell,
        bond_buy,
        equity_buy,
    } = *plan;
    if equity_sell > 0.0 && bond_sell > 0.0 {
        return Err(format!("{plan:?} sells both sleeves"));
    }
    if equity_sell > dollars(equity) || bond_sell > dollars(bond) {
        return Err(format!("{plan:?} sells more than a sleeve holds"));
    }
    if bond_buy != equity_sell || equity_buy != bond_sell {
        return Err(format!("{plan:?} buys other than what it sells"));
    }
    let after = run(account(0, equity, bond), &basket(plan))
        .ok_or_else(|| format!("the spec refuses {plan:?}"))?;
    if after.cash(0) != 0 {
        return Err(format!("{plan:?} leaves {} cents of cash", after.cash(0)));
    }
    Ok(())
}

/// A target stock fraction: all bonds, all stocks, or anything between.
fn target() -> impl Strategy<Value = f64> {
    prop_oneof![Just(0.0), Just(1.0), Just(0.5), 0.0..=1.0f64]
}

/// No band, the default, or one wide enough that many plans trade nothing.
fn band() -> impl Strategy<Value = f64> {
    prop_oneof![Just(0.0), 0.0..0.2f64]
}

/// A sleeve: empty, a cent, or up to $10 million.
fn sleeve() -> impl Strategy<Value = u64> {
    prop_oneof![Just(0u64), Just(1u64), 0..1_000_000_000u64]
}

proptest! {
    // Failures print their own minimal case; keep no regression file.
    #![proptest_config(ProptestConfig {
        cases: 2048,
        failure_persistence: None,
        ..ProptestConfig::default()
    })]

    /// As the runner calls it: no withdrawal.
    #[test]
    fn the_runner_rebalance_is_a_basket_the_spec_accepts(
        equity in sleeve(),
        bond in sleeve(),
        target in target(),
        band in band(),
    ) {
        let plan = plan_rebalance(dollars(equity), dollars(bond), target, 0.0, band);
        if let Err(disagreement) = check(equity, bond, &plan) {
            prop_assert!(false, "{disagreement}");
        }
    }
}

/// Most generated plans trade, in both directions, so the comparison is not
/// about plans that do nothing.
#[test]
fn the_generator_draws_plans_that_trade() {
    use proptest::strategy::ValueTree;
    let mut runner = proptest::test_runner::TestRunner::deterministic();
    let (mut stocks_sold, mut bonds_sold) = (0, 0);
    for _ in 0..1_000 {
        let draw = (sleeve(), sleeve(), target(), band());
        let (equity, bond, target, band) = draw.new_tree(&mut runner).unwrap().current();
        let plan = plan_rebalance(dollars(equity), dollars(bond), target, 0.0, band);
        stocks_sold += usize::from(plan.equity_sell > 0.0);
        bonds_sold += usize::from(plan.bond_sell > 0.0);
    }
    assert!(
        stocks_sold > 200 && bonds_sold > 200,
        "{stocks_sold}, {bonds_sold}"
    );
}

/// Hand-picked plans that take each path: selling stocks, selling bonds,
/// selling all of a sleeve, the full-stock target whose sum can exceed the
/// sleeves by a rounding error, a drift inside the band, and an empty account.
#[test]
fn worked_rebalances_are_baskets_the_spec_accepts() {
    for (equity, bond, target, band) in [
        (80_000, 20_000, 0.5, 0.0),  // sell $300 of stocks for bonds
        (20_000, 80_000, 0.5, 0.0),  // sell $300 of bonds for stocks
        (100_000, 0, 0.0, 0.0),      // sell every stock
        (0, 100_000, 1.0, 0.0),      // sell every bond
        (100, 10, 1.0, 0.0),         // $1.00 and $0.10, all to stocks
        (52_000, 48_000, 0.5, 0.05), // inside the band: no trade
        (0, 0, 0.5, 0.0),            // nothing to rebalance
        (1, 1, 0.3, 0.0),            // a cent in each
    ] {
        let plan = plan_rebalance(dollars(equity), dollars(bond), target, 0.0, band);
        check(equity, bond, &plan).unwrap_or_else(|why| panic!("{equity}, {bond}: {why}"));
    }
    // And the comparison can fail: selling a cent more stock than is held.
    let oversold = RebalancePlan {
        equity_sell: 800.01,
        bond_buy: 800.01,
        ..RebalancePlan::default()
    };
    assert!(check(80_000, 20_000, &oversold).is_err());
    assert!(run(account(0, 80_000, 20_000), &basket(&oversold)).is_none());
}

/// A contribution used to increase the stock target without funding it.
/// The planner sold $150 of a $50 bond sleeve. Use the $100 in cash first.
#[test]
fn a_contribution_funds_purchases_before_any_turnover() {
    let plan = plan_rebalance(800.0, 50.0, 1.0, -100.0, 0.0);
    assert_eq!(plan.bond_sell, 50.0);
    assert_eq!(plan.equity_buy, 150.0);
    assert_eq!(plan.equity_sell, 0.0);
    let after = run(account(10_000, 80_000, 5_000), &basket(&plan)).expect("funded basket");
    assert_eq!(after.cash(0), 0);
}
