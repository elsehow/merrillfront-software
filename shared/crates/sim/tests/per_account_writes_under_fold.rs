//! Integration test for merrillfront-1p9: per-account writes under
//! `fold_portfolio`.
//!
//! Before 1p9, `Strategy::fold_portfolio` mutated only the aggregate cache
//! (`PortfolioState::balance` / `stock_fraction`); the per-account
//! `accounts` map carried its YAML-load (sim-start) values forward unchanged
//! for the entire path. Consumers that read `PortfolioState::accounts()`
//! (notably `TaxAwareSequencer`) therefore saw a frozen snapshot.
//!
//! This test drives a multi-account fixture through `MCRunner` with a
//! minimal strategy that folds via [`PortfolioState::fold_accounts`], and
//! asserts every account's balance actually moved off its sim-start value
//! where market returns are nonzero.

use domain::YearMonth;
use domain::currency::Currency;
use domain::id::AccountId;
use domain::symbol::Symbol;
use domain::time::Timestamp;
use events::{EventLog, SamplerId, StrategyId};
use market::MarketObservation;
use portfolio::{AccountHoldings, Holdings};
use rust_decimal::Decimal;
use sim::StrategyView;
use sim::action::{Action, ActionKind, AllocationDecision};
use sim::portfolio_state::{AccountFold, PortfolioState};
use sim::strategy::Strategy;
use sim::{BlockBootstrapSampler, MCRunner};
use std::collections::BTreeMap;

use test_support::{monthly_turns, ts};
/// All-stocks returns each month, so balances unambiguously move.
fn series() -> Vec<MarketObservation> {
    vec![
        MarketObservation::test_fixture(YearMonth::new(2026, 1).unwrap(), 0.03, 0.001, 0.0, 0.0),
        MarketObservation::test_fixture(YearMonth::new(2026, 2).unwrap(), 0.02, 0.001, 0.0, 0.0),
        MarketObservation::test_fixture(YearMonth::new(2026, 3).unwrap(), 0.05, 0.001, 0.0, 0.0),
    ]
}

/// Minimal strategy: emits a 100%-stocks Allocation each turn and folds the
/// portfolio forward through [`PortfolioState::fold_accounts`]. No
/// withdrawals or income — isolates the per-account *return* application,
/// which is the seam 1p9 closes.
struct ReturnsOnlyStrategy {
    id: StrategyId,
    emits: Vec<ActionKind>,
}

impl ReturnsOnlyStrategy {
    fn new() -> Self {
        Self {
            id: StrategyId("returns-only".into()),
            emits: vec![ActionKind::Allocation],
        }
    }
}

impl Strategy for ReturnsOnlyStrategy {
    type PathState = ();

    fn id(&self) -> StrategyId {
        self.id.clone()
    }

    fn init_path<V: StrategyView>(&self, _view: &V, _seed: u64) {}

    fn act<V: StrategyView>(
        &self,
        _view: &V,
        _state: &(),
        _t: Timestamp,
        _seed: u64,
    ) -> Vec<Action> {
        vec![Action::Allocation(AllocationDecision {
            stock_fraction: 1.0,
            per_account: BTreeMap::new(),
        })]
    }

    fn emits(&self) -> &[ActionKind] {
        &self.emits
    }

    fn fold_portfolio<V: StrategyView>(
        &self,
        prior: PortfolioState,
        _state: &(),
        actions: &[Action],
        view: &V,
        _t: Timestamp,
    ) -> PortfolioState {
        let stock_fraction = actions
            .iter()
            .find_map(|a| match a {
                Action::Allocation(d) => Some(d.stock_fraction),
                _ => None,
            })
            .unwrap_or(prior.aggregate_stock_fraction());

        let market = view.market();
        let returns_a = market
            .latest_return_f64(&Symbol::new("SYNTH_STOCKS"))
            .expect("SYNTH_STOCKS return at turn t");
        let returns_b = market
            .latest_return_f64(&Symbol::new("SYNTH_BONDS"))
            .expect("SYNTH_BONDS return at turn t");

        let empty = BTreeMap::new();
        let empty_pa = BTreeMap::new();
        let mut next = prior;
        let aggregate_ending_balance = next.total_balance();
        next.fold_accounts(AccountFold {
            at: _t.date(),
            aggregate_ending_balance,
            stock_fraction,
            per_account_stock_fraction: &empty_pa,
            returns_a,
            returns_b,
            withdrawal_total: 0.0,
            attribution: &empty,
            income: 0.0,
        });
        next
    }
}

fn two_account_holdings(id_a: AccountId, bal_a: i64, id_b: AccountId, bal_b: i64) -> Holdings {
    let mut per_account = BTreeMap::new();
    per_account.insert(
        id_a,
        AccountHoldings {
            balance: Currency::new(Decimal::from(bal_a)),
            lots: Vec::new(),
        },
    );
    per_account.insert(
        id_b,
        AccountHoldings {
            balance: Currency::new(Decimal::from(bal_b)),
            lots: Vec::new(),
        },
    );
    Holdings { per_account }
}

#[test]
fn per_account_balances_evolve_off_sim_start_values() {
    let id_a = AccountId::new();
    let id_b = AccountId::new();
    let start_a = 60_000_i64;
    let start_b = 40_000_i64;
    let holdings = two_account_holdings(id_a, start_a, id_b, start_b);
    let initial = PortfolioState::from_holdings(&holdings);

    let sampler = BlockBootstrapSampler::new(
        series(),
        1,
        0,
        Symbol::new("SYNTH_STOCKS"),
        Symbol::new("SYNTH_BONDS"),
        Symbol::new("REAL_RATE"),
        Symbol::new("INFLATION"),
        Symbol::new("SYNTH_TIPS"),
        Symbol::new("SYNTH_CADUSD"),
        ts(2026, 1),
        SamplerId("per-account-test".into()),
    );
    let turns = monthly_turns((2026, 1), 3);
    let runner =
        MCRunner::with_strategy_and_portfolio(sampler, ReturnsOnlyStrategy::new(), turns, initial);
    let result = runner.run_path(&EventLog::in_memory(), 42);

    let final_a = result
        .portfolio_state
        .account(&id_a)
        .expect("account a")
        .balance();
    let final_b = result
        .portfolio_state
        .account(&id_b)
        .expect("account b")
        .balance();

    // The core 1p9 assertion: per-account balances are NOT frozen at their
    // sim-start values once market returns are nonzero.
    assert_ne!(
        final_a, start_a as f64,
        "account a balance frozen at sim-start; per-account write never happened"
    );
    assert_ne!(
        final_b, start_b as f64,
        "account b balance frozen at sim-start; per-account write never happened"
    );

    // All-stocks with strictly positive stock returns: both grew.
    assert!(final_a > start_a as f64);
    assert!(final_b > start_b as f64);

    // Aggregate cache invariant: balance == sum(per-account balances).
    let sum = final_a + final_b;
    assert!((result.portfolio_state.total_balance() - sum).abs() < 1e-9);
}

/// merrillfront-eo6 / ADR 0043 §2,§5: `stock_fraction` is now EMERGENT
/// (`equity.value / balance`) and `fold_accounts` does per-sleeve GROWTH, not
/// reseed-to-target. The `per_account_stock_fraction` map is a rebalance
/// TARGET consumed by the post-fold net-flow step (runner), NOT applied inside
/// `fold_accounts`. This test pins that contract: with zero returns the
/// emergent fraction stays at its sim-start value (these accounts seed
/// lot-free → 100% equity) regardless of the target overrides handed to fold.
#[test]
fn per_account_stock_fraction_override_not_applied_in_fold() {
    let id_a = AccountId::new();
    let id_b = AccountId::new();
    let holdings = two_account_holdings(id_a, 60_000, id_b, 40_000);
    let mut portfolio = PortfolioState::from_holdings(&holdings);

    // Targets handed to fold: A → 1.0, B → fallback global 0.3.
    let global_sf = 0.3_f32;
    let override_sf = 1.0_f32;
    let mut per_account_sf: BTreeMap<AccountId, f32> = BTreeMap::new();
    per_account_sf.insert(id_a, override_sf);

    // Zero returns / withdrawal / income — isolates the (lack of) in-fold
    // allocation write.
    let empty_attribution: BTreeMap<AccountId, Currency<_>> = BTreeMap::new();
    portfolio.fold_accounts(AccountFold {
        at: domain::time::Date::from_ymd(2026, 1, 1).unwrap(),
        aggregate_ending_balance: portfolio.total_balance(),
        stock_fraction: global_sf,
        per_account_stock_fraction: &per_account_sf,
        returns_a: 0.0,
        returns_b: 0.0,
        withdrawal_total: 0.0,
        attribution: &empty_attribution,
        income: 0.0,
    });

    let acct_a = portfolio.account(&id_a).expect("account A");
    let acct_b = portfolio.account(&id_b).expect("account B");

    // ADR 0043: fold does NOT rebalance to the target. Both accounts seed
    // lot-free (100% equity) and stay there under zero returns — the target
    // overrides (1.0 / 0.3) are NOT reflected in the emergent fraction here.
    assert_eq!(
        acct_a.stock_fraction(),
        1.0,
        "fold must not reseed A to its target"
    );
    assert_eq!(
        acct_b.stock_fraction(),
        1.0,
        "fold must not reseed B to the global target"
    );

    // Aggregate cache invariant holds.
    let sum: f64 = portfolio.accounts().map(|(_, a)| a.balance()).sum();
    assert!((portfolio.total_balance() - sum).abs() < 1e-9);
}

/// merrillfront-eo6 / ADR 0043 §5 (nonzero-returns variant): growth is
/// PER-SLEEVE. With both accounts seeded lot-free (100% equity), each grows at
/// the equity leg return — independent of the `per_account_stock_fraction`
/// targets, which fold no longer applies (the post-fold rebalance does).
#[test]
fn per_account_growth_is_per_sleeve_not_target_blended() {
    let id_a = AccountId::new();
    let id_b = AccountId::new();
    let bal_a = 60_000_f64;
    let bal_b = 40_000_f64;
    let holdings = two_account_holdings(id_a, bal_a as i64, id_b, bal_b as i64);
    let mut portfolio = PortfolioState::from_holdings(&holdings);

    // Targets (A → 1.0, B → global 0.0) are deliberately distinct to prove
    // they do NOT drive growth: both accounts are 100% equity by seeding.
    let global_sf = 0.0_f32;
    let override_sf = 1.0_f32;
    let mut per_account_sf: BTreeMap<AccountId, f32> = BTreeMap::new();
    per_account_sf.insert(id_a, override_sf);

    let empty_attribution: BTreeMap<AccountId, Currency<_>> = BTreeMap::new();
    portfolio.fold_accounts(AccountFold {
        at: domain::time::Date::from_ymd(2026, 1, 1).unwrap(),
        aggregate_ending_balance: portfolio.total_balance(),
        stock_fraction: global_sf,
        per_account_stock_fraction: &per_account_sf,
        returns_a: 0.10, // equity leg
        returns_b: 0.00, // bond leg
        withdrawal_total: 0.0,
        attribution: &empty_attribution,
        income: 0.0,
    });

    let acct_a = portfolio.account(&id_a).expect("account A");
    let acct_b = portfolio.account(&id_b).expect("account B");

    // Both 100%-equity accounts grew at the equity leg (10%) — NOT at a
    // target-blended rate (which would leave B flat under global sf 0.0).
    assert!(
        (acct_a.balance() - bal_a * 1.10).abs() < 1e-6,
        "A grew per-sleeve at the equity leg; got {}",
        acct_a.balance()
    );
    assert!(
        (acct_b.balance() - bal_b * 1.10).abs() < 1e-6,
        "B grew per-sleeve at the equity leg (it is 100% equity), NOT at its 0.0 target; got {}",
        acct_b.balance()
    );

    // Emergent fractions stay 100% equity (fold does not rebalance).
    assert_eq!(acct_a.stock_fraction(), 1.0);
    assert_eq!(acct_b.stock_fraction(), 1.0);

    // Aggregate cache invariant holds.
    let sum: f64 = portfolio.accounts().map(|(_, a)| a.balance()).sum();
    assert!((portfolio.total_balance() - sum).abs() < 1e-9);
}
