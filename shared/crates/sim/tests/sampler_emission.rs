//! `BlockBootstrapSampler` emission contract — sampler-layer byte-identity.
//!
//! For each turn t, the sampler emits exactly 5 `ReturnsObserved` events
//! (stocks + bonds + real_rate + inflation + synth_tips), with f32 values
//! for the first four legs bit-identical to the historical series at index
//! `block_bootstrap_indices(...)[t]` after the
//! `f32 → Decimal::from_f32_retain → Decimal::to_f32` round-trip. The
//! synth_tips leg is derived from prior + current real rates via
//! `synth_tips::synth_tips_return`: at t=0 the payload is
//! `ReturnRate::zero()` (no prior month exists); at t>0 it reflects the
//! month-over-month real-rate change (no bit-identity claim — value depends
//! on the bootstrapped index sequence).
//!
//! Uses our vendored V7 series (`market::historical::v7::SERIES`) — no
//! upstream dependency. The vendored-vs-upstream bit-for-bit check
//! previously lived in `crates/strategy/tests/cross_check.rs`
//! (retired with the Phase 2 oracle cleanup); upstream-drift detection
//! now lives in `tools/capture_layer1_fixtures/` re-runs.
//!
//! Renamed from `tpaw_end_to_end_returns.rs` (1c-era; misleading name —
//! this test has nothing to do with TPAW math; it's the sampler-emission
//! contract test).

use domain::rate::ReturnRate;
use domain::symbol::Symbol;
use domain::time::{Date, Timestamp};
use events::{EventLog, SamplerId};
use market::MarketEvent;
use market::{AssetId, MarketObservation, V7_OBSERVATIONS};
use rust_decimal::prelude::ToPrimitive;
use sim::{BlockBootstrapSampler, Sampler, SimView, block_bootstrap_indices};

use test_support::monthly_turns;
fn vendored_series() -> Vec<MarketObservation> {
    V7_OBSERVATIONS.clone()
}

/// Re-reduce a `MarketObservation`'s decomposed asset to the scalar f32
/// total — the exact same reduction the sampler does at construction.
/// Used to express the expected per-turn emission for byte-identity
/// assertions against the decomposed canonical series.
fn obs_total_f32(obs: &MarketObservation, id: AssetId) -> f32 {
    let a = &obs.assets[&id];
    (a.dividend_yield + a.interest_yield + a.price_appreciation) as f32
}

fn decode_return(env: &events::EventEnvelope) -> (Symbol, ReturnRate) {
    let MarketEvent::ReturnsObserved { symbol, return_ } =
        market::codec::decode(env).expect("ReturnsObserved decodes");
    (symbol, return_)
}

fn assert_emitted_returns_match_vendored_series(seed: u64, block_size: u32, num_months: u32) {
    let series = vendored_series();
    let series_len = series.len() as u32;
    let anchor = (2026, 1);
    let turns = monthly_turns(anchor, num_months as usize);

    let stocks_sym = Symbol::new("SYNTH_STOCKS");
    let bonds_sym = Symbol::new("SYNTH_BONDS");
    let real_rate_sym = Symbol::new("REAL_RATE");
    let inflation_sym = Symbol::new("INFLATION");
    let sampler = BlockBootstrapSampler::new(
        series.clone(),
        block_size,
        0,
        stocks_sym.clone(),
        bonds_sym.clone(),
        real_rate_sym.clone(),
        inflation_sym.clone(),
        Symbol::new("SYNTH_TIPS"),
        Symbol::new("SYNTH_CADUSD"),
        Timestamp::from_date(Date::from_ymd(anchor.0, anchor.1, 1).unwrap()),
        SamplerId("sampler-emission".into()),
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
    let mut state = sampler.init_path(&view, seed);
    let mut counter = 0u64;
    for (turn_idx, &t) in turns.iter().enumerate() {
        // A month opens with the FX level, then draws the other five legs.
        let mut events = {
            let mut month = sampler.opening(&view, &mut state, t, seed, &mut counter);
            month.extend(sampler.sample(&view, &mut state, t, seed, &mut counter));
            month
        };
        assert_eq!(
            events.len(),
            6,
            "six emissions per turn (incl. SYNTH_CADUSD)"
        );
        // Column order: the opening level is the sixth column.
        events.rotate_left(1);

        let (sym_a, ret_a) = decode_return(&events[0]);
        let (sym_b, ret_b) = decode_return(&events[1]);
        let (sym_c, ret_c) = decode_return(&events[2]);
        let (sym_d, ret_d) = decode_return(&events[3]);
        let (sym_e, ret_e) = decode_return(&events[4]);
        let (sym_f, ret_f) = decode_return(&events[5]);
        assert_eq!(sym_a, stocks_sym, "first emission is stocks");
        assert_eq!(sym_b, bonds_sym, "second emission is bonds");
        assert_eq!(sym_c, real_rate_sym, "third emission is real_rate");
        assert_eq!(sym_d, inflation_sym, "fourth emission is inflation");
        assert_eq!(sym_e.as_str(), "SYNTH_TIPS", "fifth emission is synth_tips");
        assert_eq!(
            sym_f.as_str(),
            "SYNTH_CADUSD",
            "sixth emission is cad_usd FX"
        );
        // v1.3.0.1 Task 0.3: SYNTH_TIPS payload is the
        // `synth_tips_return(prior, curr)` value. At t=0 there is no prior
        // month → emit zero; at t>0 the value depends on the bootstrapped
        // real-rate trajectory and is verified directly in
        // `crates/sim/src/block_bootstrap.rs` unit tests (not here, where
        // this test's focus is the index-driven first-four-leg bit-identity
        // contract).
        if turn_idx == 0 {
            assert_eq!(
                ret_e,
                ReturnRate::zero(),
                "t=0 synth_tips is zero (no prior real rate)"
            );
        }

        let hist_idx = expected_indices[turn_idx] as usize;
        // Cross-check against the V7-observation series at the same
        // index, reduced via the same recipe the sampler uses
        // internally. The V7 derivation-parity test
        // (`crates/market/tests/v7_derivation_parity.rs`) anchors the
        // reduction to upstream's f32 literals; this test defends the
        // index-driven sampler boundary atop that anchor.
        let obs = &series[hist_idx];
        let expected_stocks = obs_total_f32(obs, AssetId::Sp500Us);
        let expected_bonds = obs_total_f32(obs, AssetId::Treasury10YrUs);
        let expected_real_rate = obs
            .macros
            .real_rate
            .value()
            .to_f32()
            .expect("real_rate Decimal → f32 succeeds");
        let expected_inflation = obs
            .macros
            .inflation
            .value()
            .to_f32()
            .expect("inflation Decimal → f32 succeeds");
        // bead 1th: the FX leg must come from the SAME hist_idx as the other
        // five legs. The sampler emits the cad_usd LEVEL verbatim (exact
        // Decimal, no f32 reduction), so we compare ReturnRate-equality
        // directly against the same observation's macro field.
        let expected_cad_usd = ReturnRate::new(obs.macros.cad_usd.value());

        let emitted_stocks = ret_a
            .value()
            .to_f32()
            .expect("Decimal → f32 conversion succeeds");
        let emitted_bonds = ret_b
            .value()
            .to_f32()
            .expect("Decimal → f32 conversion succeeds");
        let emitted_real_rate = ret_c
            .value()
            .to_f32()
            .expect("Decimal → f32 conversion succeeds");
        let emitted_inflation = ret_d
            .value()
            .to_f32()
            .expect("Decimal → f32 conversion succeeds");

        assert_eq!(
            emitted_stocks.to_bits(),
            expected_stocks.to_bits(),
            "stocks bit-mismatch at seed={seed} block_size={block_size} \
             turn={turn_idx} hist_idx={hist_idx}",
        );
        assert_eq!(
            emitted_bonds.to_bits(),
            expected_bonds.to_bits(),
            "bonds bit-mismatch at seed={seed} block_size={block_size} \
             turn={turn_idx} hist_idx={hist_idx}",
        );
        assert_eq!(
            emitted_real_rate.to_bits(),
            expected_real_rate.to_bits(),
            "real_rate bit-mismatch at seed={seed} block_size={block_size} \
             turn={turn_idx} hist_idx={hist_idx}",
        );
        assert_eq!(
            emitted_inflation.to_bits(),
            expected_inflation.to_bits(),
            "inflation bit-mismatch at seed={seed} block_size={block_size} \
             turn={turn_idx} hist_idx={hist_idx}",
        );
        // FX (SYNTH_CADUSD) level: a month opens at the level of the row the
        // month before drew (the first month at the latest historical one),
        // so the FX leg shares the index with the equity/rate legs of the
        // month whose move it closes, and a month never reads its own row.
        let _ = expected_cad_usd;
        let opening_obs = match turn_idx.checked_sub(1) {
            Some(before) => &series[expected_indices[before] as usize],
            None => series.last().unwrap(),
        };
        assert_eq!(
            ret_f,
            ReturnRate::new(opening_obs.macros.cad_usd.value()),
            "cad_usd FX opening level mismatch at seed={seed} block_size={block_size} \
             turn={turn_idx} hist_idx={hist_idx}",
        );
    }
}

#[test]
fn vendored_series_has_known_shape() {
    let s = vendored_series();
    assert_eq!(s.len(), 1857);
    // Shape is independent of the selected data profile. Return emission is
    // checked against the selected observation at every sampled index below;
    // historical numeric fingerprints belong to private dataset validation.
    for observation in &s {
        for id in [market::AssetId::Sp500Us, market::AssetId::Treasury10YrUs] {
            let total = obs_total_f32(observation, id);
            assert!(total.is_finite() && total > -1.0);
        }
    }
    if market::SYNTHETIC_DATA {
        // First arithmetic fixture: cycle=-1, slow=-1.
        assert!((obs_total_f32(&s[0], market::AssetId::Sp500Us) + 0.055).abs() < 1e-7);
        assert!((obs_total_f32(&s[0], market::AssetId::Treasury10YrUs) - 0.0065).abs() < 1e-7);
    }
}

#[test]
fn emission_matches_indices_seed_block_size_5() {
    assert_emitted_returns_match_vendored_series(42, 5, 60);
}

#[test]
fn emission_matches_indices_seed_block_size_12() {
    assert_emitted_returns_match_vendored_series(42, 12, 60);
}

#[test]
fn emission_long_horizon() {
    // 40-year monthly horizon.
    assert_emitted_returns_match_vendored_series(12345, 12, 480);
}

#[test]
fn emission_seed_sweep() {
    for seed in 0..10u64 {
        for &block_size in &[1u32, 5, 60] {
            assert_emitted_returns_match_vendored_series(seed, block_size, 60);
        }
    }
}

/// SEAM INVARIANT on the real V7 deck (tk merrillfront-ya5h): the derived
/// SYNTH_TIPS leg is `r ≈ carry − DURATION·Δr` over the bootstrapped
/// real-rate series. At a production block boundary (block_size=60, stagger=0
/// → seam turns t>0 with `t % 60 == 0`) the prior and current real rates come
/// from non-contiguous history, so the cross-seam Δr would be a spurious
/// duration-amplified jump. The sampler must instead emit the carry-only
/// sentinel `ReturnRate::zero()` at every such seam — no delta-r spans a block
/// boundary. (t=0 is also zero, the no-prior case.)
#[test]
fn synth_tips_carries_zeroed_delta_r_at_block_seams() {
    let series = vendored_series();
    let block_size = 60u32; // production V7 block (canonical_chain.rs)
    let anchor = (2026, 1);
    // ≥2 blocks so at least one interior seam (t=60) is in range.
    let num_months = 2 * block_size + 1;
    let turns = monthly_turns(anchor, num_months as usize);

    let sampler = BlockBootstrapSampler::new(
        series,
        block_size,
        0,
        Symbol::new("SYNTH_STOCKS"),
        Symbol::new("SYNTH_BONDS"),
        Symbol::new("REAL_RATE"),
        Symbol::new("INFLATION"),
        Symbol::new("SYNTH_TIPS"),
        Symbol::new("SYNTH_CADUSD"),
        Timestamp::from_date(Date::from_ymd(anchor.0, anchor.1, 1).unwrap()),
        SamplerId("seam-emission".into()),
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

    // Sweep several seeds; the seam invariant must hold on every path.
    for seed in 0..8u64 {
        let mut state = sampler.init_path(&view, seed);
        let mut counter = 0u64;
        let mut saw_interior_seam = false;
        for (turn_idx, &t) in turns.iter().enumerate() {
            sampler.opening(&view, &mut state, t, seed, &mut counter);
            let events = sampler.sample(&view, &mut state, t, seed, &mut counter);
            let (sym, ret) = decode_return(&events[4]);
            assert_eq!(sym.as_str(), "SYNTH_TIPS", "fifth leg is synth_tips");
            if turn_idx as u32 % block_size == 0 {
                assert_eq!(
                    ret,
                    ReturnRate::zero(),
                    "SYNTH_TIPS must carry the zeroed delta-r at seam turn={turn_idx} \
                     (seed={seed}) — no delta-r may span a block boundary",
                );
                if turn_idx > 0 {
                    saw_interior_seam = true;
                }
            }
        }
        assert!(
            saw_interior_seam,
            "horizon must cover ≥1 interior seam (seed={seed})"
        );
    }
}
