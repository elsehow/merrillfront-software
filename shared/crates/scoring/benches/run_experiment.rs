//! v1.0.4 Phase B perf bench: times `run_experiment_with_paths` against
//! the same TPAW + JointMC fixture as the score-golden. Local-dev only;
//! not CI-gated. Run with `cargo bench -p scoring`.
//!
//! Fixture construction inlines the cli `finplan score` setup (no lib
//! target on cli yet); benchmark target is the path-loop + scoring +
//! aggregation cost, which is what v1.0.4 Phase D fixes will move.
//!
//! j515.1: the chain is the PRODUCTION [`sim::canonical_v3_chain`] (V7-historical
//! market), so the `SYNTH_INFLATION` leg is LIVE — every turn realizes a non-flat
//! `P(m)`, the runner prebuilds a growing price-level series, and the per-turn
//! `SimView::cashflow()` exercises that series exactly as the canonical
//! `finplan score` does. The earlier hand-built `BlockBootstrapSampler` used a
//! bare `INFLATION` symbol (≠ the `SYNTH_INFLATION` the runner reads), so the
//! price-level map stayed flat-`1.0` and the O(turns²) clone the j515.1 fix
//! elides was invisible to this bench. The path count is also lifted (see
//! `BENCH_PATHS`) so that quadratic-in-turns clone clears criterion's noise
//! floor — with 5 paths it sat inside run-to-run variance.

use std::path::PathBuf;

use criterion::{Criterion, criterion_group, criterion_main};
use events::EventLog;
use plan_loader::load_plan;
use preference::PreferenceSnapshot;
use scoring::run_experiment_with_paths;
use sim::PortfolioState;
use sim::joint_mc::JointMCSamplerChain;
use sim::optimizable::OptimizableStrategy;
use sim::runner::MCRunner;
use sim::{CanonicalChainConfig, canonical_v3_chain};
use strategy::tpaw::{TpawParams, TpawStrategy};

use test_support::monthly_turns;
const TRIAL_JSON: &str = include_str!("../../cli/tests/score_goldens/tpaw_minimal.trial.json");

/// Number of MC paths the bench scores. The price-level clone the j515.1 fix
/// elides is O(turns²) PER PATH, so a handful of paths buries it under
/// criterion's ~±8% run-to-run variance; this many makes the win measurable
/// while keeping the bench light enough for local dev (no remote box needed).
const BENCH_PATHS: usize = 48;

fn build_runner_and_inputs() -> (
    MCRunner<JointMCSamplerChain, TpawStrategy>,
    EventLog,
    Vec<u64>,
    f64,
) {
    let plan_path =
        workspace_root().join("crates/plan-loader/tests/fixtures/minimal_household.yaml");
    let plan_log = load_plan(&plan_path)
        .expect("load_plan minimal_household.yaml")
        .log;
    let trial: testkit::TrialJson = serde_json::from_str(TRIAL_JSON).expect("parse trial");
    let params: TpawParams = serde_json::from_value(trial.params).expect("parse TpawParams");

    let prefs = PreferenceSnapshot::default();
    let strategy =
        TpawStrategy::from_params(params, &plan_log, &prefs).expect("TpawStrategy::from_params");
    let horizon_months = strategy.horizon_months as u32;

    let anchor = plan_log
        .iter()
        .next()
        .map(|env| env.occurred_at)
        .expect("plan log not empty");
    let turns = monthly_turns(
        (anchor.date().year(), anchor.date().month()),
        horizon_months as usize,
    );

    // j515.1: the PRODUCTION chain (V7-historical market → live `SYNTH_INFLATION`
    // leg + live `SYNTH_CADUSD` FX leg + the vendored disability / unemployment /
    // mortality overlays). This is exactly what `finplan score` builds, so the
    // runner realizes a non-flat per-turn price level and prebuilds the growing
    // price-level series the per-turn `SimView::cashflow()` reads — the seam the
    // j515.1 copy-elision targets. (The mortality default-overlay path is used,
    // matching production's `--mortality-table` absent case.)
    let chain: JointMCSamplerChain =
        canonical_v3_chain(CanonicalChainConfig::production(anchor, None))
            .expect("build production canonical_v3_chain");

    let initial_portfolio = PortfolioState::new(1_000_000.0, 0.6);
    let runner = MCRunner::with_strategy_and_portfolio(chain, strategy, turns, initial_portfolio);

    // Scale the golden's seed set up to `BENCH_PATHS` distinct seeds so the
    // O(turns²)-per-path price-level work is measured across enough paths to
    // clear criterion noise. Seeds are derived deterministically from the
    // golden's base seeds (wrapping add) so the bench stays reproducible.
    let base = trial.seeds;
    let seeds: Vec<u64> = (0..BENCH_PATHS)
        .map(|i| {
            let b = base[i % base.len()];
            b.wrapping_add((i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15))
        })
        .collect();

    (runner, plan_log, seeds, trial.tail_alpha)
}

fn workspace_root() -> PathBuf {
    // CARGO_MANIFEST_DIR for benches in `crates/scoring` is the scoring
    // crate root; workspace root is two up.
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest_dir
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root from CARGO_MANIFEST_DIR")
        .to_path_buf()
}

fn bench_run_experiment(c: &mut Criterion) {
    let (runner, prior, seeds, tail_alpha) = build_runner_and_inputs();
    c.bench_function("run_experiment_tpaw_minimal", |b| {
        b.iter(|| run_experiment_with_paths(&runner, &prior, &seeds, tail_alpha));
    });
}

criterion_group!(benches, bench_run_experiment);
criterion_main!(benches);
