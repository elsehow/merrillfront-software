//! End-to-end smoke: `BlockBootstrapSampler` driven by `MCRunner` across a
//! 12-month horizon. Asserts the path log shape (60 events: 5 symbols ×
//! 12 turns), ordering (events in turn order), and determinism (same seed
//! → same path).

use domain::YearMonth;
use domain::symbol::Symbol;
use domain::time::Timestamp;
use events::{EventLog, SamplerId};
use market::MarketObservation;
use sim::{BlockBootstrapSampler, MCRunner};

use test_support::{monthly_turns, ts};
fn sampler_with_series(series_len: usize) -> BlockBootstrapSampler {
    let series: Vec<MarketObservation> = (0..series_len)
        .map(|i| {
            // Synthetic calendar — month index walks 1..=12 cyclically
            // starting at 1970-01. Calendar values aren't read by the
            // test; only the per-index stocks/bonds matter.
            let year = 1970 + (i / 12) as i32;
            let month = ((i % 12) + 1) as u32;
            MarketObservation::test_fixture(
                YearMonth::new(year, month).unwrap(),
                (i as f64) * 0.001,
                (i as f64) * 0.0005,
                0.0,
                0.0,
            )
        })
        .collect();
    BlockBootstrapSampler::new(
        series,
        3,
        0,
        Symbol::new("SYNTH_STOCKS"),
        Symbol::new("SYNTH_BONDS"),
        Symbol::new("REAL_RATE"),
        Symbol::new("INFLATION"),
        Symbol::new("SYNTH_TIPS"),
        Symbol::new("SYNTH_CADUSD"),
        ts(2026, 1),
        SamplerId("bb-test".into()),
    )
}

#[test]
fn twelve_month_path_has_72_events() {
    // bead 1th: the market sampler now emits SIX symbols per turn (added
    // SYNTH_CADUSD), so 12 turns × 6 = 72.
    let sampler = sampler_with_series(100);
    let turns = monthly_turns((2026, 1), 12);
    let runner = MCRunner::new(sampler, turns);
    let path = runner.run_path(&EventLog::in_memory(), 42).log;
    assert_eq!(path.len(), 72, "12 turns × 6 symbols");
}

#[test]
fn events_appear_in_turn_order() {
    let sampler = sampler_with_series(100);
    let turns = monthly_turns((2026, 1), 12);
    let expected_turns: Vec<Timestamp> = turns.clone();
    let runner = MCRunner::new(sampler, turns);
    let path = runner.run_path(&EventLog::in_memory(), 42).log;

    // Every SIX events should share an occurred_at, matching expected_turns
    // in order (bead 1th: 6 symbols per turn incl. SYNTH_CADUSD).
    let occurred: Vec<Timestamp> = path.iter().map(|e| e.occurred_at).collect();
    for (i, &t) in expected_turns.iter().enumerate() {
        assert_eq!(occurred[6 * i], t);
        assert_eq!(occurred[6 * i + 1], t);
        assert_eq!(occurred[6 * i + 2], t);
        assert_eq!(occurred[6 * i + 3], t);
        assert_eq!(occurred[6 * i + 4], t);
        assert_eq!(occurred[6 * i + 5], t);
    }
}

#[test]
fn deterministic_same_seed_same_path() {
    let sampler1 = sampler_with_series(100);
    let sampler2 = sampler_with_series(100);
    let turns = monthly_turns((2026, 1), 12);
    let r1 = MCRunner::new(sampler1, turns.clone());
    let r2 = MCRunner::new(sampler2, turns);

    let p1 = r1.run_path(&EventLog::in_memory(), 42).log;
    let p2 = r2.run_path(&EventLog::in_memory(), 42).log;

    let payloads_1: Vec<_> = p1.iter().map(|e| e.payload.clone()).collect();
    let payloads_2: Vec<_> = p2.iter().map(|e| e.payload.clone()).collect();
    assert_eq!(payloads_1, payloads_2);
}

#[test]
fn different_seed_different_path() {
    let sampler1 = sampler_with_series(100);
    let sampler2 = sampler_with_series(100);
    let turns = monthly_turns((2026, 1), 12);
    let r1 = MCRunner::new(sampler1, turns.clone());
    let r2 = MCRunner::new(sampler2, turns);

    let p1 = r1.run_path(&EventLog::in_memory(), 42).log;
    let p2 = r2.run_path(&EventLog::in_memory(), 43).log;

    let payloads_1: Vec<_> = p1.iter().map(|e| e.payload.clone()).collect();
    let payloads_2: Vec<_> = p2.iter().map(|e| e.payload.clone()).collect();
    assert_ne!(payloads_1, payloads_2, "different seeds should diverge");
}
