//! Long-horizon regression probes — documents what we can (and can't)
//! test at the single-path level for upstream-shared long-horizon bugs.
//!
//! ## Upstream bugs we inherit (by byte-identity, see 1d.6 cross-check)
//!
//! Upstream documents two long-horizon bugs:
//!
//! 1. **TPAW at 1440 months produces NaN** in `ending_balance`, panicking
//!    `partial_cmp().unwrap()` in the percentile-sort aggregation. See
//!    `~/Projects/tpaw/tests/long_horizon_tpaw_regression.rs`. The
//!    threshold is between 500 and 1000 months.
//!
//! 2. **SWR at 600 months produces explosive ending balances** (10²⁵–10¹⁶⁴).
//!    Suspected same root cause; SWR exposes it more aggressively than
//!    TPAW. See `~/Projects/tpaw/tests/explosive_ending_balance_regression.rs`.
//!
//! ## Why these aren't full regression tests at the single-path level
//!
//! Both upstream tests run the full CLI with **100 paths** + percentile
//! aggregation. The NaN surfaces during cross-path aggregation (a
//! `partial_cmp().unwrap()` in `simulate/run/run_result.rs:119`); the
//! explosive-balance shows up in percentile percentiles after many runs.
//!
//! Our current test harness (`MCRunner::run_path`) runs **one path at a
//! time** with simple fixtures; aggregation across paths isn't built yet
//! (Phase 2). At the single-path level, both regimes terminate in normal
//! "balance depleted to zero" or "balance saturated" — neither NaN nor
//! 10²⁰-style explosion are reachable through our integration surface.
//!
//! When Phase 2 lands per-MC-path scoring + aggregation, the right place
//! for percentile-aggregation regression tests is a *new* file there.
//! When the upstream root cause is fixed (per `SYNC.md`'s pinned SHA),
//! we should re-evaluate; the bug-free state is what `1440_months_*` /
//! `600_months_*` probes below quietly enforce.

use domain::YearMonth;
use market::MarketObservation;

use test_support::monthly_turns;
fn synthetic_series() -> Vec<MarketObservation> {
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
    use super::{monthly_turns, synthetic_series};
    use domain::symbol::Symbol;
    use domain::time::{Date, Timestamp};
    use events::{EventLog, SamplerId, StrategyId};
    use sim::portfolio_state::PortfolioState;
    use sim::{BlockBootstrapSampler, MCRunner};
    use strategy::tpaw::precompute::{TpawPrecomputeRunInputs, TpawPrecomputeShared};
    use strategy::tpaw::single_month::TpawRunParams;
    use strategy::tpaw::strategy::TpawStrategy;

    fn run_at_horizon(horizon: usize) -> f64 {
        let strategy = TpawStrategy::new(
            StrategyId("long-horizon-tpaw".into()),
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
                legacy_target: 0.0,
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
            vec![3.0_f32; horizon],
        );
        let runner = MCRunner::with_strategy_and_portfolio(
            BlockBootstrapSampler::new(
                synthetic_series(),
                12,
                0,
                Symbol::new("SYNTH_STOCKS"),
                Symbol::new("SYNTH_BONDS"),
                Symbol::new("REAL_RATE"),
                Symbol::new("INFLATION"),
                Symbol::new("SYNTH_TIPS"),
                Symbol::new("SYNTH_CADUSD"),
                Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap()),
                SamplerId("long-horizon-tpaw".into()),
            ),
            strategy,
            monthly_turns((2026, 1), horizon),
            PortfolioState::new(1_000_000.0, 0.0),
        );
        runner
            .run_path(&EventLog::in_memory(), 42)
            .portfolio_state
            .balance
    }

    /// Probe: single-path TPAW at 1440 months (120 years) produces a finite,
    /// non-negative balance. Upstream's NaN bug surfaces during percentile
    /// aggregation across many paths (not at single-path level), so this
    /// probe is currently green; it would fail if a single-path NaN emerged.
    #[test]
    fn single_path_at_1440_months_balance_finite_nonneg() {
        let balance = run_at_horizon(1440);
        assert!(
            balance.is_finite(),
            "single-path NaN/Inf at 1440 months: {balance}"
        );
        assert!(
            balance >= 0.0,
            "single-path negative balance at 1440 months: {balance}"
        );
    }

    /// Probe: single-path TPAW at 600 months (50 years) produces a finite,
    /// non-negative balance with no 10²⁰-style explosion. Upstream's
    /// explosive-balance bug surfaces with SWR + aggregation across paths;
    /// our single-path TPAW at 600 months stays bounded.
    #[test]
    fn single_path_at_600_months_balance_bounded() {
        let balance = run_at_horizon(600);
        assert!(
            balance.is_finite(),
            "single-path NaN/Inf at 600 months: {balance}"
        );
        assert!(
            balance >= 0.0,
            "single-path negative balance at 600 months: {balance}"
        );
        // The "explosion" the upstream test caught was 10²⁵–10¹⁶⁴. A finite
        // 50-year compounding of $1M at plausible return rates caps in the
        // $0–$100M (10⁸) range; we'll allow up to 10¹⁵ headroom before
        // calling it a bug.
        assert!(
            balance.abs() < 1e15,
            "single-path explosive balance at 600 months: {balance}"
        );
    }
}

mod spaw {
    //! SPAW long-horizon probes — single-path contract at the same
    //! horizons TPAW exercises (600 and 1440 months).
    //!
    //! ## Applicability of upstream's long-horizon bugs to SPAW
    //!
    //! Upstream's NaN-at-1440-months bug (documented in
    //! `~/Projects/tpaw/tests/long_horizon_tpaw_regression.rs`) surfaces
    //! during cross-path percentile aggregation (the `partial_cmp().unwrap()`
    //! in `run_result.rs:119`) — not at the per-month single-path level.
    //! Since SPAW shares the same `withdrawal/common` drain primitives and
    //! reads the same per-month NPV scan structure (with fixed allocation
    //! and input spending-tilt instead of Merton-derived tilt), the same
    //! aggregation-level NaN remains *latent* in SPAW; a Phase-2
    //! aggregation regression test is the right place to catch it.
    //!
    //! SPAW takes spending tilt as an explicit per-MFN input rather than
    //! deriving it via Merton's formula. TPAW's per-MFN Merton evaluation
    //! at extreme horizons is a known source of fp instability in CUDA
    //! reference paths; SPAW skips that branch entirely. So SPAW at
    //! single-path 1440 months should be at least as well-behaved as TPAW
    //! — these probes serve as leak detectors if our port drifts or if
    //! the underlying `withdrawal/common` drain primitives develop a
    //! horizon-dependent pathology.
    //!
    //! SWR's 600-month 10²⁰ explosive balance is SWR-specific (4%-rule
    //! interaction with high-return paths over very long horizons);
    //! SPAW's wealth-scaled adjustments self-regulate at long horizons,
    //! so SPAW is expected to be well-behaved at 600 months.

    use super::{monthly_turns, synthetic_series};
    use domain::symbol::Symbol;
    use domain::time::{Date, Timestamp};
    use events::{EventLog, SamplerId, StrategyId};
    use sim::portfolio_state::PortfolioState;
    use sim::{BlockBootstrapSampler, MCRunner};
    use strategy::spaw::SpawStrategy;
    use strategy::spaw::precompute::{SpawPrecomputeRunInputs, SpawPrecomputeShared};
    use strategy::spaw::single_month::SpawRunParams;

    fn run_at_horizon(horizon: usize) -> f64 {
        let strategy = SpawStrategy::new(
            StrategyId("long-horizon-spaw".into()),
            horizon,
            Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap()),
            SpawRunParams {
                withdrawal_start_month: 0,
                discretionary_spending_ceiling: None,
                discretionary_spending_floor: None,
                stock_allocation_by_mfn: vec![0.6_f32; horizon],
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
        );
        let runner = MCRunner::with_strategy_and_portfolio(
            BlockBootstrapSampler::new(
                synthetic_series(),
                12,
                0,
                Symbol::new("SYNTH_STOCKS"),
                Symbol::new("SYNTH_BONDS"),
                Symbol::new("REAL_RATE"),
                Symbol::new("INFLATION"),
                Symbol::new("SYNTH_TIPS"),
                Symbol::new("SYNTH_CADUSD"),
                Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap()),
                SamplerId("long-horizon-spaw".into()),
            ),
            strategy,
            monthly_turns((2026, 1), horizon),
            PortfolioState::new(1_000_000.0, 0.0),
        );
        runner
            .run_path(&EventLog::in_memory(), 42)
            .portfolio_state
            .balance
    }

    #[test]
    fn single_path_at_1440_months_balance_finite_nonneg() {
        let balance = run_at_horizon(1440);
        assert!(
            balance.is_finite(),
            "single-path NaN/Inf at 1440 months: {balance}"
        );
        assert!(
            balance >= 0.0,
            "single-path negative balance at 1440 months: {balance}"
        );
    }

    #[test]
    fn single_path_at_600_months_balance_bounded() {
        let balance = run_at_horizon(600);
        assert!(
            balance.is_finite(),
            "single-path NaN/Inf at 600 months: {balance}"
        );
        assert!(
            balance >= 0.0,
            "single-path negative balance at 600 months: {balance}"
        );
        assert!(
            balance.abs() < 1e15,
            "single-path explosive balance at 600 months: {balance}"
        );
    }
}
