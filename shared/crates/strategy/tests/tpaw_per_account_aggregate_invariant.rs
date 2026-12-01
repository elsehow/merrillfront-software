//! Aggregate-cache invariant for TPAW under per-account writes
//! (merrillfront-1p9).
//!
//! After every `fold_portfolio` call the module invariant must hold:
//!
//! ```text
//! state.balance == sum(state.accounts().map(|(_, a)| a.balance))
//! ```
//!
//! `MCRunner::run_path` exposes only the *final* `PortfolioState`, so to
//! assert the invariant "after every fold" we run the same deterministic
//! path at every horizon `k ∈ 1..=N`: the state returned at horizon `k`
//! is exactly the state after `k` folds. Checking it for all `k` therefore
//! checks it after every fold.
//!
//! Run on both a single-account portfolio (the golden shape — invariant is
//! the byte-identity guarantee) and a multi-account portfolio (where the
//! aggregate is genuinely recomputed from independently-evolved parts).

use domain::currency::Currency;
use domain::id::AccountId;
use domain::symbol::Symbol;
use domain::time::{Date, Timestamp};
use events::{EventLog, SamplerId, StrategyId};
use market::V7_OBSERVATIONS;
use portfolio::{AccountHoldings, Holdings};
use rust_decimal::Decimal;
use sim::portfolio_state::PortfolioState;
use sim::{BlockBootstrapSampler, MCRunner};
use std::collections::BTreeMap;
use strategy::tpaw::precompute::{TpawPrecomputeRunInputs, TpawPrecomputeShared};
use strategy::tpaw::single_month::TpawRunParams;
use strategy::tpaw::strategy::TpawStrategy;

use test_support::monthly_turns;
fn build_tpaw(horizon: usize) -> TpawStrategy {
    TpawStrategy::new(
        StrategyId("invariant-tpaw".into()),
        horizon,
        Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap()),
        TpawRunParams {
            withdrawal_start_month: 3,
            discretionary_spending_ceiling: None,
            discretionary_spending_floor: None,
            funding_rule: Default::default(),
        },
        TpawPrecomputeShared {
            annual_empirical_log_variance_stocks: 0.04,
            time_preference: 0.005,
            annual_additional_spending_tilt: 0.002,
            bequest_gamma: 4.0,
            legacy_target: 50_000.0,
        },
        TpawPrecomputeRunInputs {
            expected_monthly_stocks: 1.05_f32.powf(1.0 / 12.0) - 1.0,
            expected_monthly_bonds: 1.02_f32.powf(1.0 / 12.0) - 1.0,
            expected_annual_stocks: 0.05,
            expected_annual_bonds: 0.02,
        },
        (0..horizon).map(|m| (m as f64) * 100.0).collect(),
        vec![1500.0; horizon],
        vec![500.0; horizon],
        vec![3.0; horizon],
    )
}

fn sampler() -> BlockBootstrapSampler {
    let anchor = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
    BlockBootstrapSampler::new(
        V7_OBSERVATIONS.clone(),
        12,
        0,
        Symbol::new("SYNTH_STOCKS"),
        Symbol::new("SYNTH_BONDS"),
        Symbol::new("REAL_RATE"),
        Symbol::new("INFLATION"),
        Symbol::new("SYNTH_TIPS"),
        Symbol::new("SYNTH_CADUSD"),
        anchor,
        SamplerId("invariant-tpaw".into()),
    )
}

/// `balance` must equal the sum of per-account balances, to within f64
/// summation slack (the multi-account aggregate is `sum`, so this is exact;
/// the tolerance only guards against accidental reordering).
fn assert_invariant(state: &PortfolioState, horizon: usize) {
    let sum: f64 = state.accounts().map(|(_, a)| a.balance()).sum();
    assert!(
        (state.total_balance() - sum).abs() <= 1e-9 * sum.abs().max(1.0),
        "aggregate-cache invariant violated at horizon {horizon}: \
         balance={} sum(accounts)={}",
        state.total_balance(),
        sum
    );
}

#[test]
fn single_account_invariant_holds_after_every_fold() {
    for horizon in 1..=24 {
        let runner = MCRunner::with_strategy_and_portfolio(
            sampler(),
            build_tpaw(horizon),
            monthly_turns((2026, 1), horizon),
            PortfolioState::new(100_000.0, 0.0),
        );
        let result = runner.run_path(&EventLog::in_memory(), 42);
        assert_invariant(&result.portfolio_state, horizon);
    }
}

#[test]
fn multi_account_invariant_holds_after_every_fold() {
    let id_a = AccountId::new();
    let id_b = AccountId::new();
    for horizon in 1..=24 {
        let mut per_account = BTreeMap::new();
        per_account.insert(
            id_a,
            AccountHoldings {
                balance: Currency::new(Decimal::from(60_000)),
                lots: Vec::new(),
            },
        );
        per_account.insert(
            id_b,
            AccountHoldings {
                balance: Currency::new(Decimal::from(40_000)),
                lots: Vec::new(),
            },
        );
        let initial = PortfolioState::from_holdings(&Holdings { per_account });

        let runner = MCRunner::with_strategy_and_portfolio(
            sampler(),
            build_tpaw(horizon),
            monthly_turns((2026, 1), horizon),
            initial,
        );
        let result = runner.run_path(&EventLog::in_memory(), 42);
        assert_invariant(&result.portfolio_state, horizon);

        // Both accounts present and evolving (returns applied per account).
        assert!(result.portfolio_state.account(&id_a).is_some());
        assert!(result.portfolio_state.account(&id_b).is_some());
    }
}
