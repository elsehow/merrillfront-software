//! MCRunner integration-level property tests.
//!
//! Function-level property tests in `crates/strategy/src/{tpaw,spaw}/*.rs`
//! check invariants for each math module in isolation. This file
//! exercises the *full pipeline* — `MCRunner<BlockBootstrapSampler,
//! <Strategy>>::run_path` — over randomized inputs and asserts
//! pipeline-level invariants that no individual function owns:
//!
//! - No `NaN` in any per-month withdrawal or in the final balance.
//! - All per-month balances are finite.
//! - All withdrawals are ≥ 0 (post-clamp; ceiling/floor may force exact 0).
//! - Stock allocation fractions are in `[0, 1]`.
//!
//! Inputs are bounded to a known-safe regime (horizon ≤ 480 months,
//! reasonable balances) to avoid the 1440-month upstream NaN bug and
//! the 600-month explosive-balance bug, both documented as `#[ignore]`'d
//! regression markers in `long_horizon_regressions.rs`.

use domain::YearMonth;
use market::MarketObservation;

use test_support::monthly_turns;
fn small_synthetic_series() -> Vec<MarketObservation> {
    // 20-entry synthetic series. Deliberately includes negative and
    // positive returns; small enough that block-bootstrap exercises the
    // wrap-around behavior; large enough that block_size=12 doesn't
    // degenerate.
    (0..20)
        .map(|i| {
            MarketObservation::test_fixture(
                YearMonth::new(1970, 1 + (i as u32 % 12)).unwrap(),
                (((i as f32) * 0.001).sin() * 0.04) as f64,
                (((i as f32) * 0.002).cos() * 0.01) as f64,
                0.0,
                0.0,
            )
        })
        .collect()
}

mod tpaw {
    use super::{monthly_turns, small_synthetic_series};
    use domain::symbol::Symbol;
    use domain::time::{Date, Timestamp};
    use events::{EventLog, SamplerId, StrategyId};
    use proptest::prelude::*;
    use rust_decimal::prelude::ToPrimitive;
    use sim::action::{Action, codec as action_codec};
    use sim::portfolio_state::PortfolioState;
    use sim::{BlockBootstrapSampler, MCRunner, Strategy};
    use strategy::tpaw::precompute::{TpawPrecomputeRunInputs, TpawPrecomputeShared};
    use strategy::tpaw::single_month::TpawRunParams;
    use strategy::tpaw::strategy::TpawStrategy;

    fn build_strategy(horizon: usize, rra: f32) -> TpawStrategy {
        build_strategy_with_legacy(horizon, rra, 0.0)
    }

    /// Like `build_strategy`, but with `legacy_target` parameterized on
    /// `TpawPrecomputeShared`. Used by the bequest-monotonicity property
    /// test to vary a single dimension (`shared.legacy_target`) while
    /// keeping all other inputs fixed.
    fn build_strategy_with_legacy(horizon: usize, rra: f32, legacy_target: f64) -> TpawStrategy {
        TpawStrategy::new(
            StrategyId("property-integration-tpaw".into()),
            horizon,
            Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap()),
            TpawRunParams {
                withdrawal_start_month: 0,
                discretionary_spending_ceiling: None,
                discretionary_spending_floor: None,
                funding_rule: Default::default(),
            },
            TpawPrecomputeShared {
                annual_empirical_log_variance_stocks: 0.04,
                time_preference: 0.005,
                annual_additional_spending_tilt: 0.0,
                bequest_gamma: 4.0,
                legacy_target,
            },
            TpawPrecomputeRunInputs {
                expected_monthly_stocks: 1.05_f32.powf(1.0 / 12.0) - 1.0,
                expected_monthly_bonds: 1.02_f32.powf(1.0 / 12.0) - 1.0,
                expected_annual_stocks: 0.05,
                expected_annual_bonds: 0.02,
            },
            vec![100.0_f64; horizon],
            vec![50.0_f64; horizon],
            vec![25.0_f64; horizon],
            vec![rra; horizon],
        )
    }

    fn run_path_and_collect_actions(
        initial: f64,
        horizon: usize,
        rra: f32,
        seed: u64,
    ) -> (PortfolioState, Vec<Action>) {
        let strategy = build_strategy(horizon, rra);
        let series = small_synthetic_series();
        let anchor = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let turns = monthly_turns((2026, 1), horizon);
        let sampler = BlockBootstrapSampler::new(
            series,
            5,
            0,
            Symbol::new("SYNTH_STOCKS"),
            Symbol::new("SYNTH_BONDS"),
            Symbol::new("REAL_RATE"),
            Symbol::new("INFLATION"),
            Symbol::new("SYNTH_TIPS"),
            Symbol::new("SYNTH_CADUSD"),
            anchor,
            SamplerId("property-integration-tpaw".into()),
        );
        let runner = MCRunner::with_strategy_and_portfolio(
            sampler,
            strategy,
            turns,
            PortfolioState::new(initial, 0.0),
        );
        let result = runner.run_path(&EventLog::in_memory(), seed);

        let actions: Vec<Action> = result
            .log
            .iter()
            .filter_map(|e| {
                if e.variant.starts_with("Action::") {
                    Some(action_codec::decode(e).expect("our actions decode"))
                } else {
                    None
                }
            })
            .collect();
        (result.portfolio_state, actions)
    }

    proptest! {
        #![proptest_config(ProptestConfig {
            cases: 50,
            .. ProptestConfig::default()
        })]

        /// No NaN appears anywhere in the per-month outputs or final balance.
        #[test]
        fn no_nan_anywhere(
            initial in 10_000.0_f64..10_000_000.0,
            horizon in 12usize..480,
            rra in 0.5_f32..15.0,
            seed in any::<u64>(),
        ) {
            let (end_state, actions) = run_path_and_collect_actions(initial, horizon, rra, seed);
            prop_assert!(end_state.balance.is_finite(), "final balance is NaN/Inf");
            prop_assert!(end_state.stock_fraction.is_finite(), "final stock_fraction is NaN/Inf");
            for (i, a) in actions.iter().enumerate() {
                match a {
                    Action::Withdrawal(w) => {
                        let e = w.essential.amount().to_f64().unwrap_or(f64::NAN);
                        let f = w.flexible.amount().to_f64().unwrap_or(f64::NAN);
                        let d = w.discretionary.amount().to_f64().unwrap_or(f64::NAN);
                        prop_assert!(e.is_finite() && f.is_finite() && d.is_finite(),
                            "withdrawal NaN at action[{}]: e={} f={} d={}", i, e, f, d);
                    }
                    Action::Allocation(a) => {
                        prop_assert!(a.stock_fraction.is_finite(),
                            "allocation NaN at action[{}]: {}", i, a.stock_fraction);
                    }
                    // TPAW/SPAW (the strategies these properties run against)
                    // do not emit AllocationByWeights or Trade; these arms are
                    // here for exhaustiveness, not coverage.
                    Action::AllocationByWeights(_) => {}
                    Action::Trade(_) => {}
                    // Injected by the tax-settlement rewriter / runner, never
                    // emitted by a strategy — dead in these test paths.
                    Action::ExogenousDebit { .. } => {}
                    // Life component only (zrxu); dead in these base-strategy
                    // test paths.
                    Action::ExogenousCredit { .. } => {}
                    // Annuity component only (n7b); dead in these base-strategy
                    // test paths.
                    Action::RegisterCashflowStream(_) => {}
                    // DI benefit recovery stop only (mlmh / ADR 0095); dead in
                    // these base-strategy test paths.
                    Action::StopCashflowStream(_) => {}
                    Action::SetHousingPosition { .. } => {}
                    Action::RealizeHomeSaleGain { .. } => {}
                    Action::ModifyCashflowStream { .. } => {}
                }
            }
        }

        /// All per-month withdrawals are ≥ 0 (essential/flexible/discretionary
        /// individually; post-clamp the strategy may emit exact zeros, but
        /// never negative).
        #[test]
        fn withdrawals_non_negative(
            initial in 10_000.0_f64..10_000_000.0,
            horizon in 12usize..480,
            rra in 0.5_f32..15.0,
            seed in any::<u64>(),
        ) {
            let (_, actions) = run_path_and_collect_actions(initial, horizon, rra, seed);
            for (i, a) in actions.iter().enumerate() {
                if let Action::Withdrawal(w) = a {
                    let e = w.essential.amount().to_f64().unwrap();
                    let f = w.flexible.amount().to_f64().unwrap();
                    let d = w.discretionary.amount().to_f64().unwrap();
                    prop_assert!(e >= 0.0, "essential < 0 at action[{}]: {}", i, e);
                    prop_assert!(f >= 0.0, "flexible < 0 at action[{}]: {}", i, f);
                    prop_assert!(d >= 0.0, "discretionary < 0 at action[{}]: {}", i, d);
                }
            }
        }

        /// Stock allocation is in [0, 1] every turn.
        #[test]
        fn allocation_in_unit_interval(
            initial in 10_000.0_f64..10_000_000.0,
            horizon in 12usize..480,
            rra in 0.5_f32..15.0,
            seed in any::<u64>(),
        ) {
            let (_, actions) = run_path_and_collect_actions(initial, horizon, rra, seed);
            for (i, a) in actions.iter().enumerate() {
                if let Action::Allocation(d) = a {
                    prop_assert!(d.stock_fraction >= 0.0 && d.stock_fraction <= 1.0,
                        "stock_fraction out of [0,1] at action[{}]: {}", i, d.stock_fraction);
                }
            }
        }

        /// Final balance is finite and ≥ 0 (post-withdrawal, may collapse to
        /// 0 if insufficient funds; never negative).
        #[test]
        fn final_balance_finite_nonnegative(
            initial in 10_000.0_f64..10_000_000.0,
            horizon in 12usize..480,
            rra in 0.5_f32..15.0,
            seed in any::<u64>(),
        ) {
            let (end_state, _) = run_path_and_collect_actions(initial, horizon, rra, seed);
            prop_assert!(end_state.balance.is_finite(), "non-finite: {}", end_state.balance);
            prop_assert!(end_state.balance >= 0.0, "negative: {}", end_state.balance);
        }

        /// Bequest-monotonicity: with all other inputs fixed, increasing
        /// `shared.legacy_target` strictly increases `legacy_npv_month_0`
        /// at `init_path` time. Standard Merton-bequest property — at the
        /// planning level this is sharp because the math is deterministic
        /// (`precompute.rs::compute_legacy_npv`): `legacy_npv = legacy_target /
        /// (1 + r_legacy)^exponent`, with `r_legacy > 0` and the denominator
        /// strictly positive. We exercise it through `init_path` (rather than
        /// the raw precompute) to lock the property at the strategy boundary.
        #[test]
        fn bequest_target_increases_legacy_npv(
            horizon in 12usize..240,
            rra in 0.5_f32..15.0,
            bequest_low in 0.0_f64..100_000.0,
            bequest_delta in 1_000.0_f64..1_000_000.0,
        ) {
            let strat_low = build_strategy_with_legacy(horizon, rra, bequest_low);
            let strat_high = build_strategy_with_legacy(horizon, rra, bequest_low + bequest_delta);

            // Minimal SimView — mirrors `init_path_constructs_valid_state` in
            // `crates/strategy/src/tpaw/strategy.rs`.
            let log = EventLog::in_memory();
            let portfolio = PortfolioState::new(100_000.0, 0.6);
            let market = market::MarketState::empty();
            let cashflow = cashflow::CashflowState::empty();
            let preference = preference::PreferenceSnapshot::default();
            let household = sim::HouseholdSnapshot::empty();
            let tax = sim::TaxState::default();
            let horizon_range = domain::time::TimeRange::new(
                Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap()),
                horizon as u32,
            );
            let view = sim::view::SimView::new(
                &log, &portfolio, &market, &cashflow, &preference, &household, &tax, &horizon_range,
            );

            let state_low = strat_low.init_path(&view, 42);
            let state_high = strat_high.init_path(&view, 42);

            prop_assert!(
                state_high.legacy_npv_month_0 > state_low.legacy_npv_month_0,
                "expected legacy_npv_month_0 strictly higher for legacy_target={} \
                 (got {}) than for legacy_target={} (got {})",
                bequest_low + bequest_delta, state_high.legacy_npv_month_0,
                bequest_low, state_low.legacy_npv_month_0,
            );

            // Sanity: legacy_target == 0 ⇒ legacy_npv_month_0 == 0
            // (the lower bound on bequest_low is 0.0, but only fires when
            // proptest happens to sample exactly 0; check structurally).
            if bequest_low == 0.0 {
                prop_assert_eq!(
                    state_low.legacy_npv_month_0, 0.0,
                    "legacy_target=0 must give legacy_npv_month_0=0"
                );
            }
        }
    }
}

mod spaw {
    use super::{monthly_turns, small_synthetic_series};
    use domain::symbol::Symbol;
    use domain::time::{Date, Timestamp};
    use events::{EventLog, SamplerId, StrategyId};
    use proptest::prelude::*;
    use rust_decimal::prelude::ToPrimitive;
    use sim::action::{Action, codec as action_codec};
    use sim::portfolio_state::PortfolioState;
    use sim::{BlockBootstrapSampler, MCRunner};
    use strategy::spaw::SpawStrategy;
    use strategy::spaw::precompute::{SpawPrecomputeRunInputs, SpawPrecomputeShared};
    use strategy::spaw::single_month::SpawRunParams;

    fn build_strategy(
        horizon: usize,
        stock_allocation: f32,
        withdrawal_start: usize,
    ) -> SpawStrategy {
        let withdrawal_start = withdrawal_start.min(horizon.saturating_sub(1));
        SpawStrategy::new(
            StrategyId("property-integration-spaw".into()),
            horizon,
            Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap()),
            SpawRunParams {
                withdrawal_start_month: withdrawal_start,
                discretionary_spending_ceiling: None,
                discretionary_spending_floor: None,
                stock_allocation_by_mfn: vec![stock_allocation; horizon],
            },
            SpawPrecomputeShared { legacy_target: 0.0 },
            SpawPrecomputeRunInputs {
                expected_monthly_stocks: 1.05_f32.powf(1.0 / 12.0) - 1.0,
                expected_monthly_bonds: 1.02_f32.powf(1.0 / 12.0) - 1.0,
            },
            vec![100.0_f64; horizon],
            vec![50.0_f64; horizon],
            vec![25.0_f64; horizon],
            vec![0.0_f32; horizon],
        )
    }

    fn run_path_and_collect_actions(
        initial: f64,
        horizon: usize,
        stock_allocation: f32,
        withdrawal_start: usize,
        seed: u64,
    ) -> (PortfolioState, Vec<Action>) {
        let strategy = build_strategy(horizon, stock_allocation, withdrawal_start);
        let series = small_synthetic_series();
        let anchor = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let turns = monthly_turns((2026, 1), horizon);
        let sampler = BlockBootstrapSampler::new(
            series,
            5,
            0,
            Symbol::new("SYNTH_STOCKS"),
            Symbol::new("SYNTH_BONDS"),
            Symbol::new("REAL_RATE"),
            Symbol::new("INFLATION"),
            Symbol::new("SYNTH_TIPS"),
            Symbol::new("SYNTH_CADUSD"),
            anchor,
            SamplerId("property-integration-spaw".into()),
        );
        let runner = MCRunner::with_strategy_and_portfolio(
            sampler,
            strategy,
            turns,
            PortfolioState::new(initial, 0.0),
        );
        let result = runner.run_path(&EventLog::in_memory(), seed);

        let actions: Vec<Action> = result
            .log
            .iter()
            .filter_map(|e| {
                if e.variant.starts_with("Action::") {
                    Some(action_codec::decode(e).expect("our actions decode"))
                } else {
                    None
                }
            })
            .collect();
        (result.portfolio_state, actions)
    }

    proptest! {
        #![proptest_config(ProptestConfig {
            cases: 50,
            .. ProptestConfig::default()
        })]

        /// Pipeline-level invariants: no NaN, finite balance, withdrawals ≥ 0,
        /// stock_fraction ∈ [0, 1]. Combined into one proptest since each
        /// individual check is cheap and consolidating keeps shrinkage focused.
        #[test]
        fn spaw_mcrunner_emits_finite_no_nan(
            initial_balance in 1_000.0_f64..1_000_000.0,
            horizon in 12usize..240,
            stock_allocation in 0.0_f32..=1.0,
            seed in any::<u64>(),
            withdrawal_start in 0usize..24,
        ) {
            let (end_state, actions) = run_path_and_collect_actions(
                initial_balance, horizon, stock_allocation, withdrawal_start, seed,
            );

            // Final state: finite + non-negative.
            prop_assert!(end_state.balance.is_finite(), "final balance NaN/Inf: {}", end_state.balance);
            prop_assert!(end_state.balance >= 0.0, "final balance negative: {}", end_state.balance);
            prop_assert!(end_state.stock_fraction.is_finite(), "final stock_fraction NaN/Inf");

            // Two actions per turn × horizon turns.
            prop_assert_eq!(actions.len(), horizon * 2);

            for (i, a) in actions.iter().enumerate() {
                match a {
                    Action::Withdrawal(w) => {
                        let e = w.essential.amount().to_f64().unwrap_or(f64::NAN);
                        let f = w.flexible.amount().to_f64().unwrap_or(f64::NAN);
                        let d = w.discretionary.amount().to_f64().unwrap_or(f64::NAN);
                        prop_assert!(e.is_finite() && f.is_finite() && d.is_finite(),
                            "withdrawal NaN at action[{}]: e={} f={} d={}", i, e, f, d);
                        prop_assert!(e >= 0.0, "essential < 0 at action[{}]: {}", i, e);
                        prop_assert!(f >= 0.0, "flexible < 0 at action[{}]: {}", i, f);
                        prop_assert!(d >= 0.0, "discretionary < 0 at action[{}]: {}", i, d);
                    }
                    Action::Allocation(d) => {
                        prop_assert!(d.stock_fraction.is_finite(),
                            "allocation NaN at action[{}]: {}", i, d.stock_fraction);
                        prop_assert!(d.stock_fraction >= 0.0 && d.stock_fraction <= 1.0,
                            "stock_fraction out of [0,1] at action[{}]: {}", i, d.stock_fraction);
                    }
                    // TPAW/SPAW (the strategies these properties run against)
                    // do not emit AllocationByWeights or Trade; these arms are
                    // here for exhaustiveness, not coverage.
                    Action::AllocationByWeights(_) => {}
                    Action::Trade(_) => {}
                    // Injected by the tax-settlement rewriter / runner, never
                    // emitted by a strategy — dead in these test paths.
                    Action::ExogenousDebit { .. } => {}
                    // Life component only (zrxu); dead in these base-strategy
                    // test paths.
                    Action::ExogenousCredit { .. } => {}
                    // Annuity component only (n7b); dead in these base-strategy
                    // test paths.
                    Action::RegisterCashflowStream(_) => {}
                    // DI benefit recovery stop only (mlmh / ADR 0095); dead in
                    // these base-strategy test paths.
                    Action::StopCashflowStream(_) => {}
                    Action::SetHousingPosition { .. } => {}
                    Action::RealizeHomeSaleGain { .. } => {}
                    Action::ModifyCashflowStream { .. } => {}
                }
            }
        }
    }
}
