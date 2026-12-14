//! Frozen-driver parity gate (ADR 0073 follow-on, bead z1t0).
//!
//! Contract under test: a `ReplayChain` built from a strategy-free capture
//! must make any strategy's path **byte-identical** to running it against
//! the live chain — full event log (ids, payloads, actors, timestamps) and
//! final portfolio state. Two arms with different wealth paths (initial
//! $1M vs $3M) replay the SAME capture, mirroring cross-trial reuse in a
//! BO study; the `MemberDeceased::wealth_at_death` re-read is what makes
//! that valid, and a coverage assertion proves it actually fired.

use std::path::PathBuf;

use domain::time::Timestamp;
use events::EventLog;
use plan_loader::load_plan;
use preference::PreferenceSnapshot;
use sim::joint_mc::JointMCSamplerChain;
use sim::optimizable::OptimizableStrategy;
use sim::runner::MCRunner;
use sim::{CanonicalChainConfig, PortfolioState, ReplayChain, canonical_v3_chain};
use strategy::tpaw::{TpawParams, TpawStrategy};

use test_support::monthly_turns;
const TRIAL_JSON: &str = include_str!("../../cli/tests/score_goldens/tpaw_minimal.trial.json");
const SEEDS: [u64; 4] = [11, 22, 33, 44];

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

struct Fixture {
    plan_log: EventLog,
    turns: Vec<Timestamp>,
    anchor: Timestamp,
}

fn fixture() -> (Fixture, TpawStrategy) {
    let plan_path =
        workspace_root().join("crates/plan-loader/tests/fixtures/minimal_household.yaml");
    let plan_log = load_plan(&plan_path).expect("load_plan").log;
    let trial: testkit::TrialJson = serde_json::from_str(TRIAL_JSON).expect("parse trial");
    let params: TpawParams = serde_json::from_value(trial.params).expect("parse TpawParams");
    let prefs = PreferenceSnapshot::default();
    let strategy = TpawStrategy::from_params(params, &plan_log, &prefs).expect("from_params");
    let anchor = plan_log
        .iter()
        .next()
        .map(|env| env.occurred_at)
        .expect("plan log not empty");
    let turns = monthly_turns(
        (anchor.date().year(), anchor.date().month()),
        strategy.horizon_months,
    );
    (
        Fixture {
            plan_log,
            turns,
            anchor,
        },
        strategy,
    )
}

/// Production chain: V7-historical market, default-overlay mortality (real
/// in-horizon deaths), live disability/unemployment/FX.
fn live_chain(anchor: Timestamp) -> JointMCSamplerChain {
    canonical_v3_chain(CanonicalChainConfig::production(anchor, None)).expect("build chain")
}

#[test]
fn replay_is_byte_identical_to_live_chain_across_wealth_arms() {
    // ONE fixture for capture and both arms: load_plan mints fresh
    // MemberIds per call, so a driver is only valid against the exact
    // compiled plan log it was captured from (see module docs).
    let (fx, _strategy) = fixture();

    let replay = ReplayChain::capture(live_chain(fx.anchor), &fx.plan_log, &fx.turns, &SEEDS);

    let mut deaths_seen = 0usize;
    let mut wealth_patch_proven = 0usize;

    for initial_wealth in [1_000_000.0_f64, 3_000_000.0] {
        // One portfolio per arm: PortfolioState::new mints a fresh synthetic
        // AccountId, and withdrawal attributions embed it — both runners
        // must share the instance, exactly as one process would.
        let portfolio = PortfolioState::new(initial_wealth, 0.6);
        // Live arm.
        let live_runner = MCRunner::with_strategy_and_portfolio(
            live_chain(fx.anchor),
            TpawStrategy::from_params(
                serde_json::from_value(
                    serde_json::from_str::<testkit::TrialJson>(TRIAL_JSON)
                        .unwrap()
                        .params,
                )
                .unwrap(),
                &fx.plan_log,
                &PreferenceSnapshot::default(),
            )
            .unwrap(),
            fx.turns.clone(),
            portfolio.clone(),
        );
        // Replay arm: same capture for BOTH wealth arms (cross-trial reuse).
        let replay_runner = MCRunner::with_strategy_and_portfolio(
            replay.clone(),
            TpawStrategy::from_params(
                serde_json::from_value(
                    serde_json::from_str::<testkit::TrialJson>(TRIAL_JSON)
                        .unwrap()
                        .params,
                )
                .unwrap(),
                &fx.plan_log,
                &PreferenceSnapshot::default(),
            )
            .unwrap(),
            fx.turns.clone(),
            portfolio,
        );

        for &seed in &SEEDS {
            let live = live_runner.run_path(&fx.plan_log, seed);
            let rep = replay_runner.run_path(&fx.plan_log, seed);

            let live_events: Vec<_> = live.log.iter().collect();
            let rep_events: Vec<_> = rep.log.iter().collect();
            assert_eq!(
                live_events.len(),
                rep_events.len(),
                "event count (seed {seed}, wealth {initial_wealth})"
            );
            for (i, (a, b)) in live_events.iter().zip(&rep_events).enumerate() {
                assert_eq!(
                    **a, **b,
                    "envelope {i} differs (seed {seed}, wealth {initial_wealth})"
                );
                if a.variant == plan::codec::household::MEMBER_DECEASED_VARIANT {
                    deaths_seen += 1;
                    // The captured (NoStrategy) driver's death envelope must
                    // carry a DIFFERENT wealth than the strategy run's — i.e.
                    // the replay-side re-read did real work; byte-equality
                    // above proves it reproduced the live value.
                    let captured_raw = replay
                        .drivers()
                        .find(|d| d.seed == seed)
                        .unwrap()
                        .emissions
                        .iter()
                        .flatten()
                        .find(|e| e.variant == plan::codec::household::MEMBER_DECEASED_VARIANT)
                        .expect("capture drew the same death");
                    if captured_raw.payload != a.payload {
                        wealth_patch_proven += 1;
                    }
                }
            }
            assert_eq!(
                live.portfolio_state, rep.portfolio_state,
                "portfolio state (seed {seed}, wealth {initial_wealth})"
            );
            assert_eq!(
                live.realized_price_level_by_month, rep.realized_price_level_by_month,
                "price levels (seed {seed}, wealth {initial_wealth})"
            );
        }
    }

    assert!(
        deaths_seen > 0,
        "no in-horizon death across {} seeds — wealth-patch path not exercised",
        SEEDS.len()
    );
    assert!(
        wealth_patch_proven > 0,
        "death payloads matched the NoStrategy capture verbatim — the wealth re-read \
         did nothing, so cross-strategy validity is untested"
    );
}

#[test]
fn driver_serde_round_trips() {
    let (fx, _strategy) = fixture();
    let replay = ReplayChain::capture(live_chain(fx.anchor), &fx.plan_log, &fx.turns, &SEEDS[..1]);
    let driver = replay.drivers().next().unwrap();
    let json = serde_json::to_string(driver).expect("serialize");
    let back: sim::FrozenDriver = serde_json::from_str(&json).expect("deserialize");
    assert!(*driver == back, "serde round-trip changed the driver");
}
