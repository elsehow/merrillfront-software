//! merrillfront-j515.2 micro-bench: isolates the per-turn cost of building the
//! cashflow view that the strategy `act()` hot path pays.
//!
//! Each strategy `act()` (and its `fold_portfolio` twin) used to call
//! `view.cashflow()` ~6 times per turn — once each for live income, essential,
//! flex, plus 3 inside the `per_month_entry` dirty-guard. `SimView::cashflow()`
//! pays a `BTreeMap<YearMonth, Decimal>` price-level-series clone PER CALL (the
//! seam j515.1 trimmed but did not eliminate), so on a deep turn (≈700-month
//! horizon, full realized series) those calls are the dominant per-turn alloc.
//! j515.2 builds the view ONCE per turn and threads `&cf` to every read,
//! collapsing 6→1 (and another 6→1 in `fold_portfolio`).
//!
//! The end-to-end `run_experiment` bench can't resolve this delta — it is
//! buried under sampler + scoring + aggregation cost and ~±5% run-to-run
//! variance. This bench measures the EXACT operation whose frequency changed:
//! `view.cashflow()` on a production-scale view (real cashflow state from the
//! minimal household, an FX-bearing `SYNTH_CADUSD` market, and a ≈700-entry
//! realized price-level series). The two functions call it 6× vs 1× per
//! "turn"; the gap IS the per-turn `act()` saving (×2 with `fold_portfolio`).
//!
//! `cargo bench -p scoring --bench cashflow_view_build`. Local-dev only.

use std::collections::BTreeMap;
use std::hint::black_box;
use std::path::PathBuf;

use cashflow::CashflowState;
use cashflow::schedule::YearMonth;
use criterion::{Criterion, criterion_group, criterion_main};
use domain::id::EventId;
use domain::rate::ReturnRate;
use domain::symbol::Symbol;
use domain::time::{Date, TimeRange, Timestamp};
use events::{Actor, EventLog, SamplerId, SystemActor};
use market::MarketState;
use market::codec;
use market::events::MarketEvent;
use plan_loader::load_plan;
use preference::PreferenceSnapshot;
use rust_decimal::Decimal;
use sim::PortfolioState;
use sim::household_state::HouseholdSnapshot;
use sim::tax_state::TaxState;
use sim::view::SimView;

/// Horizon length of the realized price-level series, matching a DEEP turn of
/// the ≈700-month canonical horizon (where the per-call clone is largest).
const SERIES_MONTHS: usize = 720;

/// How many `view.cashflow()` calls the OLD per-turn `act()` made (live income
/// + essential + flex + 3 in `per_month_entry`'s guard). j515.2 makes it 1.
const OLD_CALLS_PER_TURN: usize = 6;

fn workspace_root() -> PathBuf {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest_dir
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root from CARGO_MANIFEST_DIR")
        .to_path_buf()
}

/// Real cashflow state from the minimal-household plan (same fixture the
/// `run_experiment` bench / score-golden use) — so the per-month flow sums the
/// view computes are representative, not empty.
fn cashflow_state() -> CashflowState {
    let plan_path =
        workspace_root().join("crates/plan-loader/tests/fixtures/minimal_household.yaml");
    let plan_log = load_plan(&plan_path)
        .expect("load_plan minimal_household.yaml")
        .log;
    CashflowState::from_log(&plan_log)
}

/// A `MarketState` carrying a realized `SYNTH_CADUSD` level, so the view takes
/// the production `with_fx_and_price_level_per_month` branch (FX scalar + the
/// price-level clone), exactly like a per-turn view in the canonical chain.
fn fx_market_state() -> MarketState {
    let at = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
    let actor = Actor::System(SystemActor::Sampler(SamplerId("bench".into())));
    let payload = MarketEvent::ReturnsObserved {
        symbol: Symbol::new("SYNTH_CADUSD"),
        // USD/CAD level ≈ 1.35 — a non-parity rate so the FX leg is live.
        return_: ReturnRate::new(Decimal::from_f64_retain(1.35).unwrap()),
    };
    let env = codec::encode(&payload, EventId::new(), at, at, actor);
    let mut log = EventLog::in_memory();
    log.append(env).expect("append CADUSD observation");
    MarketState::from_log(&log)
}

/// A realized price-level series of `SERIES_MONTHS` entries — the per-turn map
/// `SimView::cashflow()` clones on every call. Sized to a deep turn so the
/// clone cost matches production (the series grows with the turn index).
fn price_level_series() -> (BTreeMap<YearMonth, Decimal>, Decimal) {
    let mut levels = BTreeMap::new();
    let mut p = 1.0_f64;
    let start = YearMonth::new(2026, 1).unwrap();
    for i in 0..SERIES_MONTHS {
        p *= 1.0 + 0.0025; // ~3%/yr realized inflation, like the V7 series.
        levels.insert(
            start.add_months(i),
            Decimal::from_f64_retain(p).unwrap_or(Decimal::ONE),
        );
    }
    let fallback = Decimal::from_f64_retain(p).unwrap_or(Decimal::ONE);
    (levels, fallback)
}

fn bench_cashflow_view(c: &mut Criterion) {
    // Owned state lives for the whole bench; `SimView` borrows it per call.
    let cashflow = cashflow_state();
    let market = fx_market_state();
    let portfolio = PortfolioState::default();
    let prefs = PreferenceSnapshot::default();
    let household = HouseholdSnapshot::empty();
    let tax = TaxState::default();
    let horizon = TimeRange::new(
        Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap()),
        SERIES_MONTHS as u32,
    );
    let series = price_level_series();
    // `cashflow()` reads the live `CashflowState` / `MarketState`, not the log —
    // an empty log is faithful for this seam (held in a binding so the view's
    // borrow outlives `make_view`).
    let unused_log = EventLog::in_memory();

    // Build the view exactly as the runner does per turn: flat constructor +
    // the prebuilt price-level series. The view itself is cheap to make; the
    // cost is `cashflow()`'s per-call price-level-series clone.
    let make_view = || {
        SimView::new(
            &unused_log,
            &portfolio,
            &market,
            &cashflow,
            &prefs,
            &household,
            &tax,
            &horizon,
        )
        .with_price_level_series(Some(series.clone()))
    };

    // OLD frequency: 6 `cashflow()` builds per turn.
    c.bench_function("cashflow_view_build_x6_per_turn", |b| {
        let view = make_view();
        b.iter(|| {
            for _ in 0..OLD_CALLS_PER_TURN {
                black_box(view.cashflow());
            }
        });
    });

    // NEW frequency (j515.2): 1 `cashflow()` build per turn.
    c.bench_function("cashflow_view_build_x1_per_turn", |b| {
        let view = make_view();
        b.iter(|| {
            black_box(view.cashflow());
        });
    });
}

criterion_group!(benches, bench_cashflow_view);
criterion_main!(benches);
