//! Tax-on scoring benchmark (merrillfront-cr6r / epic ly6).
//!
//! Times `run_experiment_with_rewriter` with the real tax-aware chain —
//! `ChainedRewriter(SequencerRewriter(Proportional), TaxSettlementRewriter)` —
//! on a full-horizon household (~59 years → ~700 monthly turns). Mirrors the
//! `finplan score --sequencer proportional` debit pipeline
//! (`cli/src/bin/finplan/score.rs::run_with_strategy_tax_aware`), minus the
//! report-side `path_tax_totals` extractor (private to the binary): the
//! per-path cost this measures is the in-path `TaxSettlementRewriter` work,
//! which is what the ly6 quadratics live in.
//!
//! The full horizon is load-bearing here: the settlement quadratics are in the
//! per-December whole-log re-fold and the per-turn `last_death` scan, so they
//! only show up across a long path — the `score-golden` minimal fixture would
//! hide them. Local-dev only; not CI-gated. Run with
//! `cargo bench -p tax-optimize`.

use std::collections::BTreeMap;
use std::path::PathBuf;

use criterion::{Criterion, criterion_group, criterion_main};
use domain::AccountType;
use domain::id::AccountId;
use domain::symbol::Symbol;
use events::{EventLog, SamplerId};
use market::V7_OBSERVATIONS;
use plan_loader::load_plan;
use preference::PreferenceSnapshot;
use scoring::run_experiment_with_rewriter;
use sim::block_bootstrap::BlockBootstrapSampler;
use sim::joint_mc::JointMCSamplerChain;
use sim::mortality::{MortalitySampler, MortalityTable};
use sim::optimizable::OptimizableStrategy;
use sim::runner::MCRunner;
use strategy::tpaw::{TpawParams, TpawStrategy};
use tax::ca::CaLossCarryforward;
use tax::us::loss_carryover::UsCapitalLossCarryover;
use tax_optimize::sequencing::ProportionalSequencer;
use tax_optimize::{ChainedRewriter, SequencerRewriter, TaxSettlementRewriter};

use test_support::monthly_turns;
const TRIAL_JSON: &str = include_str!("../../cli/tests/score_goldens/tpaw_minimal.trial.json");

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root from CARGO_MANIFEST_DIR")
        .to_path_buf()
}

#[allow(clippy::type_complexity)]
fn build_runner_and_inputs() -> (
    MCRunner<JointMCSamplerChain, TpawStrategy>,
    EventLog,
    Vec<u64>,
    f64,
    BTreeMap<AccountId, AccountType>,
) {
    build_runner_and_inputs_from("crates/plan-loader/tests/fixtures/minimal_household.yaml")
}

/// Income-heavy arm (epic merrillfront-q49a / task 4mqs): same builder pointed
/// at `income_heavy_household.yaml` (2 adults, 8 recurring income streams, 108
/// per-year income lump sums, ~59y horizon). The denser log makes each December
/// settlement's whole-log re-fold heavy, so the pre-cache per-December O(Y²)
/// re-fold + per-turn `last_death` scan is visible — and the q49a incremental
/// cache's collapse of it is measurable.
#[allow(clippy::type_complexity)]
fn build_income_heavy_runner_and_inputs() -> (
    MCRunner<JointMCSamplerChain, TpawStrategy>,
    EventLog,
    Vec<u64>,
    f64,
    BTreeMap<AccountId, AccountType>,
) {
    build_runner_and_inputs_from("crates/plan-loader/tests/fixtures/income_heavy_household.yaml")
}

#[allow(clippy::type_complexity)]
fn build_runner_and_inputs_from(
    fixture_rel_path: &str,
) -> (
    MCRunner<JointMCSamplerChain, TpawStrategy>,
    EventLog,
    Vec<u64>,
    f64,
    BTreeMap<AccountId, AccountType>,
) {
    let plan_path = workspace_root().join(fixture_rel_path);
    let plan_log = load_plan(&plan_path)
        .unwrap_or_else(|e| panic!("load_plan {fixture_rel_path}: {e}"))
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

    // Same symbol names as the real tax-aware pipeline (score.rs).
    let market = BlockBootstrapSampler::new(
        V7_OBSERVATIONS.clone(),
        60,
        0,
        Symbol::new("SYNTH_STOCKS"),
        Symbol::new("SYNTH_BONDS"),
        Symbol::new("SYNTH_REAL_RATE"),
        Symbol::new("SYNTH_INFLATION"),
        Symbol::new("SYNTH_TIPS"),
        Symbol::new("SYNTH_CADUSD"),
        anchor,
        SamplerId("bench-market".into()),
    );
    let mortality_path =
        workspace_root().join("crates/sim/data/mortality/statcan_life_table_2026.toml");
    let table = MortalityTable::load_from_file(&mortality_path).expect("load mortality table");
    let mortality = MortalitySampler::new(table, SamplerId("bench-mortality".into()));
    let disability_dir = workspace_root().join("crates/sim/data/disability");
    let disability_data =
        sim::disability::DisabilityData::load_from_dir(&disability_dir).expect("load disability");
    let disability = sim::disability::DisabilitySampler::new(
        disability_data,
        SamplerId("bench-disability".into()),
    );
    let unemployment_dir = workspace_root().join("crates/sim/data/unemployment");
    let unemployment_data = sim::unemployment::UnemploymentData::load_from_dir(&unemployment_dir)
        .expect("load unemployment");
    let unemployment = sim::unemployment::UnemploymentSampler::new(
        unemployment_data,
        SamplerId("bench-unemployment".into()),
    );
    let chain = JointMCSamplerChain {
        market,
        disability,
        unemployment,
        forced_move: sim::forced_move::ForcedMoveSampler::new(
            sim::forced_move::ForcedMoveParams::default(),
            "bench",
        ),
        mortality,
    };

    let runner = MCRunner::with_strategy_from_log(chain, strategy, turns, &plan_log)
        .expect("build runner from plan log");

    // Per-AccountId → AccountType lookup the sequencer + settlement rewriter
    // both carry (score.rs:553-560).
    let accounts =
        events::project(&plan_log, &portfolio::AccountProjection, None).expect("project accounts");
    let account_types: BTreeMap<AccountId, AccountType> = accounts
        .iter()
        .map(|(id, acct)| (*id, acct.account_type))
        .collect();

    (
        runner,
        plan_log,
        trial.seeds,
        trial.tail_alpha,
        account_types,
    )
}

// The `&make_rewriter` arguments are deliberate, not needless borrows: the
// rewriter factories are captured by `b.iter`'s `FnMut` closure and can't be
// moved out of it, so each iteration passes a fresh shared reference (which
// itself implements `Fn`).
#[allow(clippy::needless_borrows_for_generic_args)]
fn bench_tax_settlement(c: &mut Criterion) {
    let (runner, prior, seeds, tail_alpha, account_types) = build_runner_and_inputs();

    let make_rewriter = || {
        ChainedRewriter::new(
            SequencerRewriter::new(ProportionalSequencer, account_types.clone()),
            TaxSettlementRewriter::new(
                account_types.clone(),
                BTreeMap::<domain::id::MemberId, CaLossCarryforward>::new(),
                UsCapitalLossCarryover::zero(),
            ),
        )
    };

    c.bench_function("tax_settlement_tpaw_full_horizon", |b| {
        b.iter(|| {
            run_experiment_with_rewriter(
                &runner,
                &prior,
                &seeds,
                tail_alpha,
                &make_rewriter,
                |_result| 0u8,
            )
            .unwrap()
        });
    });

    // No-tax arm on the IDENTICAL runner/horizon/seeds: the IdentityRewriter is
    // the no-op the plain run uses. The delta vs the tax arm above is the pure
    // TaxSettlementRewriter cost — the ceiling on what the ly6 settlement-fold
    // fixes can buy.
    let make_identity = || sim::IdentityRewriter;
    c.bench_function("no_tax_identity_tpaw_full_horizon", |b| {
        b.iter(|| {
            run_experiment_with_rewriter(
                &runner,
                &prior,
                &seeds,
                tail_alpha,
                &make_identity,
                |_result| 0u8,
            )
            .unwrap()
        });
    });

    // Income-heavy arm (epic merrillfront-q49a / task 4mqs). Same tax-aware
    // chain as `tax_settlement_tpaw_full_horizon`, on the dense fixture where
    // the per-December settlement fold is heavy enough for the O(Y²) (and the
    // q49a cache's collapse of it) to register against the base sim. The
    // full-horizon MC run is slow, so this arm uses criterion's minimum sample
    // size (10) to keep a measurement run tractable; the existing two arms keep
    // criterion's default sampling.
    let (ih_runner, ih_prior, ih_seeds, ih_tail_alpha, ih_account_types) =
        build_income_heavy_runner_and_inputs();
    let make_ih_rewriter = || {
        ChainedRewriter::new(
            SequencerRewriter::new(ProportionalSequencer, ih_account_types.clone()),
            TaxSettlementRewriter::new(
                ih_account_types.clone(),
                BTreeMap::<domain::id::MemberId, CaLossCarryforward>::new(),
                UsCapitalLossCarryover::zero(),
            ),
        )
    };
    let mut ih_group = c.benchmark_group("income_heavy");
    ih_group.sample_size(10);
    ih_group.bench_function("tax_settlement_income_heavy_full_horizon", |b| {
        b.iter(|| {
            run_experiment_with_rewriter(
                &ih_runner,
                &ih_prior,
                &ih_seeds,
                ih_tail_alpha,
                &make_ih_rewriter,
                |_result| 0u8,
            )
            .unwrap()
        });
    });
    ih_group.finish();
}

criterion_group!(benches, bench_tax_settlement);
criterion_main!(benches);
