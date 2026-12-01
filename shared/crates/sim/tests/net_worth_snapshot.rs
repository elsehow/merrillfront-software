//! Integration test: `snapshot_months` config drives a
//! `PortfolioEvent::BalanceObserved` net-worth snapshot (ADR 0061), readable
//! via `SimView::net_worth_at_snapshot`.
//!
//! Covers:
//! - a configured month `k` emits exactly one `BalanceObserved` at month `k`,
//!   and `view.net_worth_at_snapshot(k)` returns it;
//! - a snapshot at/after the horizon end equals the terminal
//!   `view.portfolio().balance_f64()` (terminal equivalence);
//! - `net_worth_at_snapshot(j)` for an unconfigured `j` returns `None`;
//! - the DEFAULT (empty `snapshot_months`) emits NO `BalanceObserved` event
//!   (the no-op guarantee that keeps existing goldens byte-identical).

use domain::YearMonth;
use domain::symbol::Symbol;
use events::{EventLog, SamplerId};
use market::MarketObservation;
use sim::{BlockBootstrapSampler, CompletedPathScratch, MCRunner, PortfolioState};

use test_support::{monthly_turns, ts};
fn small_series() -> Vec<MarketObservation> {
    vec![
        MarketObservation::test_fixture(YearMonth::new(2026, 1).unwrap(), 0.01, 0.002, 0.0, 0.0),
        MarketObservation::test_fixture(YearMonth::new(2026, 2).unwrap(), 0.02, 0.003, 0.0, 0.0),
    ]
}

fn sampler() -> BlockBootstrapSampler {
    BlockBootstrapSampler::new(
        small_series(),
        1,
        0,
        Symbol::new("SYNTH_STOCKS"),
        Symbol::new("SYNTH_BONDS"),
        Symbol::new("REAL_RATE"),
        Symbol::new("INFLATION"),
        Symbol::new("SYNTH_TIPS"),
        Symbol::new("SYNTH_CADUSD"),
        ts(2026, 1),
        SamplerId("sampler-test".into()),
    )
}

#[test]
fn configured_month_emits_one_balance_observed_at_that_month() {
    let turns = monthly_turns((2026, 1), 6);
    let runner = MCRunner::new(sampler(), turns).with_snapshot_months([2u32]);
    let result = runner.run_path(&EventLog::in_memory(), 42);

    let snaps: Vec<_> = result
        .log
        .iter()
        .filter(|e| e.variant == "PortfolioEvent::BalanceObserved")
        .collect();
    assert_eq!(
        snaps.len(),
        1,
        "exactly one snapshot for one configured month"
    );

    // It occurred at month 2 (Mar 2026, two months from start).
    let start = ts(2026, 1);
    let m = snaps[0].occurred_at.months_since(start);
    assert_eq!(m, 2, "snapshot occurred at the configured month index");

    // Readable via the view accessor at month 2; absent elsewhere.
    let mut scratch = CompletedPathScratch::new();
    let view = runner.view_for_completed_path(&result, &mut scratch);
    assert!(view.net_worth_at_snapshot(2).is_some());
    assert!(view.net_worth_at_snapshot(0).is_none());
    assert!(view.net_worth_at_snapshot(5).is_none());
}

#[test]
fn snapshot_at_horizon_end_equals_terminal_balance() {
    // 6 turns (months 0..=5). Configure a snapshot at the LAST turn (month 5);
    // its recorded net worth must equal the terminal portfolio balance.
    let turns = monthly_turns((2026, 1), 6);
    let runner = MCRunner::with_strategy_and_portfolio(
        sampler(),
        sim::NoStrategy,
        turns,
        PortfolioState::new(100_000.0, 0.6),
    )
    .with_snapshot_months([5u32]);
    let result = runner.run_path(&EventLog::in_memory(), 42);

    let mut scratch = CompletedPathScratch::new();
    let view = runner.view_for_completed_path(&result, &mut scratch);

    let terminal = view.portfolio().balance_f64();
    let snap = view
        .net_worth_at_snapshot(5)
        .expect("snapshot recorded at terminal month");
    // Snapshot stores Currency (Decimal) and reads back as f64; the roundtrip
    // is lossless at these magnitudes, but compare with a cent tolerance to be
    // robust to Decimal rounding.
    assert!(
        (snap - terminal).abs() < 0.01,
        "snapshot net worth {snap} == terminal balance {terminal}"
    );
}

#[test]
fn default_empty_snapshot_months_emits_no_balance_observed() {
    let turns = monthly_turns((2026, 1), 6);
    // No `.with_snapshot_months(...)` — default empty.
    let runner = MCRunner::new(sampler(), turns);
    let result = runner.run_path(&EventLog::in_memory(), 42);

    let count = result
        .log
        .iter()
        .filter(|e| e.variant == "PortfolioEvent::BalanceObserved")
        .count();
    assert_eq!(count, 0, "default-empty config emits no snapshot events");

    let mut scratch = CompletedPathScratch::new();
    let view = runner.view_for_completed_path(&result, &mut scratch);
    for m in 0..6 {
        assert!(
            view.net_worth_at_snapshot(m).is_none(),
            "no snapshot at any month under default config"
        );
    }
}
