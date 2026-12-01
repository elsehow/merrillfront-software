//! `MarketSpec::GlobalDeveloped` sampler-emission contract (ADR 0090 inc2).
//!
//! Drives the panel deck (built via the `from_columns` seam, the exact path
//! `canonical_chain::build_market` uses) and asserts the core **time-block
//! coherence** property: at every turn, *every* country's emitted leg is read
//! from the SAME shared `block_bootstrap_indices` index — i.e. the emitted
//! cross-section is one real historical calendar month (ADR 0029, extended
//! across countries). Reuses the verbatim `block_bootstrap_indices` kernel; the
//! only thing wider than V7 is the column list.

use domain::rate::ReturnRate;
use domain::time::{Date, Timestamp};
use events::{EventLog, SamplerId};
use market::MarketEvent;
use sim::global_developed::{GlobalEquity, GlobalSafeAsset, global_developed_columns};
use sim::{BlockBootstrapSampler, Column, Sampler, SimView, block_bootstrap_indices};

use test_support::monthly_turns;
fn decode(env: &events::EventEnvelope) -> (String, ReturnRate) {
    let MarketEvent::ReturnsObserved { symbol, return_ } =
        market::codec::decode(env).expect("ReturnsObserved decodes");
    (symbol.as_str().to_string(), return_)
}

/// The `Sampled` series of each column, in column order — the per-turn
/// expectation (`series[hist_idx]`).
fn deck(housing: bool) -> Vec<Column> {
    if housing {
        sim::global_developed::global_developed_columns_with_housing(
            GlobalEquity::CapWeight,
            GlobalSafeAsset::NominalBill,
        )
    } else {
        global_developed_columns(GlobalEquity::CapWeight, GlobalSafeAsset::NominalBill)
    }
}
fn expected_columns(housing: bool) -> Vec<(String, Vec<ReturnRate>)> {
    deck(housing)
        .into_iter()
        .map(|c| match c {
            Column::Sampled { symbol, series } => (symbol.as_str().to_string(), series),
            Column::Derived { .. } => panic!("GlobalDeveloped emits no Derived columns"),
        })
        .collect()
}

#[test]
fn every_turn_emits_one_coherent_cross_section() {
    assert_coherent_cross_section(false);
}

#[test]
fn nominal_housing_inputs_share_the_equity_month_across_bootstrap_seams() {
    assert_coherent_cross_section(true);
}

fn assert_coherent_cross_section(housing: bool) {
    let seed = 0xC0FFEE;
    let block_size = 120; // ADR §2 default
    let num_months = if housing { 241 } else { 48 };
    let anchor = (2026, 1);

    let cols = expected_columns(housing);
    if housing {
        for name in [
            sim::inflation::CA_CONTRACT,
            sim::global_developed::CA_NOMINAL_GOVERNMENT_RATE,
            "SYNTH_US_CONTRACT_INFLATION",
            "SYNTH_CADUSD",
            "SYNTH_HOUSE_CAPGAIN",
        ] {
            assert!(
                cols.iter().any(|(symbol, _)| symbol == name),
                "missing contract leg {name}"
            );
        }
    }
    let n_cols = cols.len();
    // Two GBL legs per country + the SYNTH_STOCKS / SYNTH_BONDS / SYNTH_CADUSD
    // triple + the six foreign-dividend legs.
    assert!(
        n_cols >= 4,
        "two GBL legs per country + synth triple + dividend legs"
    );
    let series_len = cols[0].1.len() as u32;

    let sampler = BlockBootstrapSampler::from_columns(
        deck(housing),
        block_size,
        0,
        Timestamp::from_date(Date::from_ymd(anchor.0, anchor.1, 1).unwrap()),
        SamplerId("gd-emission".into()),
    );
    let expected_indices = block_bootstrap_indices(seed, block_size, 0, num_months, series_len);

    let log = EventLog::in_memory();
    let portfolio = sim::PortfolioState::default();
    let market = market::MarketState::empty();
    let cashflow = cashflow::CashflowState::empty();
    let preference = preference::PreferenceSnapshot::default();
    let household = sim::HouseholdSnapshot::empty();
    let tax = sim::TaxState::default();
    let horizon = domain::time::TimeRange::new(domain::time::Timestamp::now(), 0);
    let view = SimView::new(
        &log,
        &portfolio,
        &market,
        &cashflow,
        &preference,
        &household,
        &tax,
        &horizon,
    );

    let turns = monthly_turns(anchor, num_months as usize);
    let mut state = sampler.init_path(&view, seed);
    let mut counter = 0u64;
    for (turn_idx, &t) in turns.iter().enumerate() {
        let events = sampler.sample(&view, &mut state, t, seed, &mut counter);
        assert_eq!(
            events.len(),
            n_cols,
            "one emission per column ({n_cols}) at turn {turn_idx}"
        );
        let hist_idx = expected_indices[turn_idx] as usize;
        // COHERENCE: every leg, in column order, equals its series at the SAME
        // shared hist_idx — so the whole emitted cross-section is one real month.
        // The property under test is CROSS-LEG coherence (all 76 legs share one
        // index), NOT the index sequence itself — `block_bootstrap_indices` is
        // the V7-golden-locked kernel and is verified in its own unit tests; here
        // we reuse it to derive the expectation, so a bug *inside* the kernel
        // would not surface in this test (by design).
        for (k, env) in events.iter().enumerate() {
            let (sym, ret) = decode(env);
            let (exp_sym, exp_series) = &cols[k];
            assert_eq!(&sym, exp_sym, "turn {turn_idx} leg {k}: symbol/order");
            assert_eq!(
                ret, exp_series[hist_idx],
                "turn {turn_idx} leg {sym}: value must be series[{hist_idx}]"
            );
        }
    }
}

#[test]
fn determinism_same_seed_same_emission() {
    let seed = 7;
    let bs = 120;
    let n = 24;
    let anchor = (2026, 1);

    let run = || {
        let sampler = BlockBootstrapSampler::from_columns(
            global_developed_columns(GlobalEquity::CapWeight, GlobalSafeAsset::NominalBill),
            bs,
            0,
            Timestamp::from_date(Date::from_ymd(anchor.0, anchor.1, 1).unwrap()),
            SamplerId("gd-determinism".into()),
        );
        let log = EventLog::in_memory();
        let portfolio = sim::PortfolioState::default();
        let market = market::MarketState::empty();
        let cashflow = cashflow::CashflowState::empty();
        let preference = preference::PreferenceSnapshot::default();
        let household = sim::HouseholdSnapshot::empty();
        let tax = sim::TaxState::default();
        let horizon = domain::time::TimeRange::new(domain::time::Timestamp::now(), 0);
        let view = SimView::new(
            &log,
            &portfolio,
            &market,
            &cashflow,
            &preference,
            &household,
            &tax,
            &horizon,
        );
        let mut state = sampler.init_path(&view, seed);
        let mut counter = 0u64;
        let mut out = Vec::new();
        for &t in &monthly_turns(anchor, n) {
            for env in sampler.sample(&view, &mut state, t, seed, &mut counter) {
                out.push(decode(&env));
            }
        }
        out
    };
    assert_eq!(run(), run(), "same seed → identical emission stream");
}
