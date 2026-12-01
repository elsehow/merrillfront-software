//! Integration test: `SimView::market()` reads the returns emitted by a
//! `BlockBootstrapSampler` run through `MCRunner`.
//!
//! Validates the View pattern end-to-end:
//! 1. Sampler emits `MarketEvent::ReturnsObserved` events as part of its
//!    `sample()` output.
//! 2. The events accumulate in the path's `EventLog` via `MCRunner::run_path`.
//! 3. A fresh `SimView` over the final log can be queried for the latest
//!    return per symbol — both as `Decimal` (`ReturnRate`) and as `f64`.
//! 4. The latest return matches the historical-series value at the index
//!    the block-bootstrap algorithm picked for the final turn.

use domain::YearMonth;
use domain::symbol::Symbol;
use events::{EventLog, SamplerId};
use market::MarketObservation;
use rust_decimal::prelude::ToPrimitive;
use sim::{BlockBootstrapSampler, MCRunner, SimView, block_bootstrap_indices};

use test_support::{monthly_turns, ts};
fn small_series() -> Vec<MarketObservation> {
    vec![
        MarketObservation::test_fixture(YearMonth::new(2026, 1).unwrap(), 0.01, 0.002, 0.0, 0.0),
        MarketObservation::test_fixture(YearMonth::new(2026, 2).unwrap(), 0.02, 0.003, 0.0, 0.0),
        MarketObservation::test_fixture(YearMonth::new(2026, 3).unwrap(), -0.05, 0.001, 0.0, 0.0),
        MarketObservation::test_fixture(YearMonth::new(2026, 4).unwrap(), 0.07, 0.004, 0.0, 0.0),
    ]
}

#[test]
fn empty_log_has_no_market_observations() {
    let log = EventLog::in_memory();
    let portfolio = sim::PortfolioState::default();
    let market_state = market::MarketState::empty();
    let cashflow_state = cashflow::CashflowState::empty();
    let preference_state = preference::PreferenceSnapshot::default();
    let household_state = sim::HouseholdSnapshot::empty();
    let tax_state = sim::TaxState::default();
    let horizon = domain::time::TimeRange::new(domain::time::Timestamp::now(), 0);
    let view = SimView::new(
        &log,
        &portfolio,
        &market_state,
        &cashflow_state,
        &preference_state,
        &household_state,
        &tax_state,
        &horizon,
    );
    let market = view.market();
    assert_eq!(market.symbol_count(), 0);
    assert!(market.latest_return(&Symbol::new("SYNTH_STOCKS")).is_none());
}

#[test]
fn market_view_reads_returns_after_single_turn_run() {
    let series = small_series();
    let block_size = 1;
    let seed = 42;

    let stocks_sym = Symbol::new("SYNTH_STOCKS");
    let bonds_sym = Symbol::new("SYNTH_BONDS");
    let sampler = BlockBootstrapSampler::new(
        series.clone(),
        block_size,
        0,
        stocks_sym.clone(),
        bonds_sym.clone(),
        Symbol::new("REAL_RATE"),
        Symbol::new("INFLATION"),
        Symbol::new("SYNTH_TIPS"),
        Symbol::new("SYNTH_CADUSD"),
        ts(2026, 1),
        SamplerId("market-view-test".into()),
    );
    let turns = monthly_turns((2026, 1), 1);
    let runner = MCRunner::new(sampler, turns);
    let log = runner.run_path(&EventLog::in_memory(), seed).log;

    // Verify the log has the expected events (6 per turn × 1 turn = 6;
    // bead 1th added the SYNTH_CADUSD leg)
    assert_eq!(log.len(), 6);

    // SimView reads the latest return.
    let portfolio = sim::PortfolioState::default();
    let market_state = market::MarketState::from_log(&log);
    let cashflow_state = cashflow::CashflowState::empty();
    let preference_state = preference::PreferenceSnapshot::default();
    let household_state = sim::HouseholdSnapshot::empty();
    let tax_state = sim::TaxState::default();
    let horizon = domain::time::TimeRange::new(domain::time::Timestamp::now(), 0);
    let view = SimView::new(
        &log,
        &portfolio,
        &market_state,
        &cashflow_state,
        &preference_state,
        &household_state,
        &tax_state,
        &horizon,
    );
    let market = view.market();

    let stocks_dec = market
        .latest_return(&stocks_sym)
        .expect("stocks return observed");
    let bonds_dec = market
        .latest_return(&bonds_sym)
        .expect("bonds return observed");

    // Determine what the bootstrap picked for turn 0.
    let indices = block_bootstrap_indices(seed, block_size, 0, 1, series.len() as u32);
    let picked = &series[indices[0] as usize];
    let picked_stocks = (picked.assets[&market::AssetId::Sp500Us].dividend_yield
        + picked.assets[&market::AssetId::Sp500Us].interest_yield
        + picked.assets[&market::AssetId::Sp500Us].price_appreciation)
        as f32;
    let picked_bonds = (picked.assets[&market::AssetId::Treasury10YrUs].dividend_yield
        + picked.assets[&market::AssetId::Treasury10YrUs].interest_yield
        + picked.assets[&market::AssetId::Treasury10YrUs].price_appreciation)
        as f32;

    // Decimal accessor matches the historical series value (within
    // Decimal::from_f32_retain precision).
    let stocks_f32 = stocks_dec.value().to_f32().expect("Decimal → f32 succeeds");
    let bonds_f32 = bonds_dec.value().to_f32().expect("Decimal → f32 succeeds");
    assert_eq!(stocks_f32.to_bits(), picked_stocks.to_bits());
    assert_eq!(bonds_f32.to_bits(), picked_bonds.to_bits());

    // f64 accessor agrees with the Decimal accessor.
    let stocks_f64 = market.latest_return_f64(&stocks_sym).unwrap();
    let stocks_dec_as_f64 = stocks_dec.value().to_f64().unwrap();
    assert!(
        (stocks_f64 - stocks_dec_as_f64).abs() < 1e-12,
        "f64 accessor agrees with Decimal: f64={stocks_f64} dec={stocks_dec_as_f64}"
    );
}

#[test]
fn market_view_reflects_latest_after_multi_turn_run() {
    let series = small_series();
    let block_size = 1;
    let seed = 42;
    let num_months = 12;

    let stocks_sym = Symbol::new("SYNTH_STOCKS");
    let bonds_sym = Symbol::new("SYNTH_BONDS");
    let sampler = BlockBootstrapSampler::new(
        series.clone(),
        block_size,
        0,
        stocks_sym.clone(),
        bonds_sym.clone(),
        Symbol::new("REAL_RATE"),
        Symbol::new("INFLATION"),
        Symbol::new("SYNTH_TIPS"),
        Symbol::new("SYNTH_CADUSD"),
        ts(2026, 1),
        SamplerId("market-view-test".into()),
    );
    let turns = monthly_turns((2026, 1), num_months as usize);
    let runner = MCRunner::new(sampler, turns);
    let log = runner.run_path(&EventLog::in_memory(), seed).log;

    let portfolio = sim::PortfolioState::default();
    let market_state = market::MarketState::from_log(&log);
    let cashflow_state = cashflow::CashflowState::empty();
    let preference_state = preference::PreferenceSnapshot::default();
    let household_state = sim::HouseholdSnapshot::empty();
    let tax_state = sim::TaxState::default();
    let horizon = domain::time::TimeRange::new(domain::time::Timestamp::now(), 0);
    let view = SimView::new(
        &log,
        &portfolio,
        &market_state,
        &cashflow_state,
        &preference_state,
        &household_state,
        &tax_state,
        &horizon,
    );
    let market = view.market();

    // The latest return must be the one at the *last* turn (occurred_at
    // == ts(2026, 12)), per MarketProjection's by-occurred_at semantics.
    let indices = block_bootstrap_indices(seed, block_size, 0, num_months, series.len() as u32);
    let last_picked = &series[indices[(num_months - 1) as usize] as usize];
    let last_picked_stocks = (last_picked.assets[&market::AssetId::Sp500Us].dividend_yield
        + last_picked.assets[&market::AssetId::Sp500Us].interest_yield
        + last_picked.assets[&market::AssetId::Sp500Us].price_appreciation)
        as f32;

    let stocks_dec = market.latest_return(&stocks_sym).expect("observed");
    let stocks_f32 = stocks_dec.value().to_f32().unwrap();
    assert_eq!(
        stocks_f32.to_bits(),
        last_picked_stocks.to_bits(),
        "latest return must reflect the final turn's draw"
    );
}
