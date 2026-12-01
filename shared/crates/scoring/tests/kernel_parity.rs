//! Kernel-v1 parity gate (ADR 0073, bead 4947).
//!
//! Contract: `KernelRunner::run_path` over a captured `FrozenDriver` must
//! produce a **`PathScore` equal** to `MCRunner::run_path` with the live
//! chain — same strategy, same seed, hazards ON (production V7 chain:
//! live market/inflation/FX, vendored disability + unemployment, real
//! mortality), snapshot months configured.
//!
//! Two fixtures:
//! - minimal (one member, one scalar account) — the base case;
//! - two-member + TWO-ACCOUNT portfolio — exercises first-death
//!   member-causal cashflow truncation, last-death termination, and the
//!   per-account sleeve-growth path the kernel's rebalance mirror must get
//!   exactly right (sleeve composition feeds future growth).

use std::path::PathBuf;
use std::time::Instant;

use domain::id::AccountId;
use domain::time::Timestamp;
use events::EventLog;
use plan_loader::load_plan;
use portfolio::{AccountHoldings, Holdings};
use preference::PreferenceSnapshot;
use rust_decimal::Decimal;
use scoring::score_path;
use sim::joint_mc::JointMCSamplerChain;
use sim::optimizable::OptimizableStrategy;
use sim::runner::{CompletedPathScratch, MCRunner};
use sim::{CanonicalChainConfig, KernelRunner, PortfolioState, ReplayChain, canonical_v3_chain};
use strategy::tpaw::{TpawParams, TpawStrategy};

use test_support::monthly_turns;
const TRIAL_JSON: &str = include_str!("../../cli/tests/score_goldens/tpaw_minimal.trial.json");
const SEEDS: [u64; 5] = [7, 19, 23, 41, 57];
/// Months-from-horizon-start for the nw snapshot (≈ Oct-2040 from a 2026
/// anchor; any in-horizon month exercises the path).
const SNAPSHOT_MONTH: u32 = 173;

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

fn load_fixture(file: &str) -> (EventLog, Vec<Timestamp>, Timestamp) {
    let plan_log =
        load_plan(workspace_root().join(format!("crates/plan-loader/tests/fixtures/{file}")))
            .expect("load_plan")
            .log;
    let anchor = plan_log
        .iter()
        .next()
        .map(|env| env.occurred_at)
        .expect("plan log not empty");
    // Horizon from a throwaway strategy build (horizon_months is a plan
    // property).
    let horizon_months = tpaw(&plan_log).horizon_months as u32;
    let turns = monthly_turns(
        (anchor.date().year(), anchor.date().month()),
        horizon_months as usize,
    );
    (plan_log, turns, anchor)
}

fn tpaw(plan_log: &EventLog) -> TpawStrategy {
    let trial: testkit::TrialJson = serde_json::from_str(TRIAL_JSON).expect("parse trial");
    let params: TpawParams = serde_json::from_value(trial.params).expect("parse TpawParams");
    TpawStrategy::from_params(params, plan_log, &PreferenceSnapshot::default())
        .expect("from_params")
}

fn live_chain(anchor: Timestamp) -> JointMCSamplerChain {
    canonical_v3_chain(CanonicalChainConfig::production(anchor, None)).expect("build chain")
}

fn assert_kernel_matches_oracle(fixture_file: &str, portfolio: PortfolioState, label: &str) {
    let (plan_log, turns, anchor) = load_fixture(fixture_file);

    let capture = ReplayChain::capture(live_chain(anchor), &plan_log, &turns, &SEEDS);

    let oracle = MCRunner::with_strategy_and_portfolio(
        live_chain(anchor),
        tpaw(&plan_log),
        turns.clone(),
        portfolio.clone(),
    )
    .with_snapshot_months([SNAPSHOT_MONTH]);
    let kernel = KernelRunner::new(tpaw(&plan_log), turns.clone(), portfolio)
        .with_snapshot_months([SNAPSHOT_MONTH]);

    let (mut oracle_time, mut kernel_time) = (0.0f64, 0.0f64);
    let mut deaths_seen = 0usize;
    for driver in capture.drivers() {
        let seed = driver.seed;

        let t0 = Instant::now();
        let o = oracle.run_path(&plan_log, seed);
        oracle_time += t0.elapsed().as_secs_f64();

        let t1 = Instant::now();
        let k = kernel.run_path(&plan_log, driver);
        kernel_time += t1.elapsed().as_secs_f64();

        deaths_seen += o
            .log
            .iter()
            .filter(|e| e.variant == plan::codec::household::MEMBER_DECEASED_VARIANT)
            .count();

        let mut so = CompletedPathScratch::new();
        let vo = oracle.view_for_completed_path(&o, &mut so);
        let po = score_path(&vo);

        let mut sk = CompletedPathScratch::new();
        let vk = oracle.view_for_completed_path(&k, &mut sk);
        let pk = score_path(&vk);

        assert_eq!(
            po, pk,
            "[{label}] PathScore mismatch (seed {seed}):\n oracle: {po:?}\n kernel: {pk:?}"
        );
        assert_eq!(
            o.portfolio_state.total_balance().to_bits(),
            k.portfolio_state.total_balance().to_bits(),
            "[{label}] terminal balance differs (seed {seed})"
        );
    }
    assert!(
        deaths_seen > 0,
        "[{label}] no in-horizon deaths across {} seeds — hazard handling untested",
        SEEDS.len()
    );
    eprintln!(
        "[{label}] oracle {:.1} ms/path | kernel {:.3} ms/path | {:.0}x ({} seeds)",
        oracle_time * 1e3 / SEEDS.len() as f64,
        kernel_time * 1e3 / SEEDS.len() as f64,
        oracle_time / kernel_time,
        SEEDS.len()
    );
}

#[test]
fn kernel_pathscore_matches_oracle_minimal() {
    assert_kernel_matches_oracle(
        "minimal_household.yaml",
        PortfolioState::new(1_000_000.0, 0.6),
        "minimal",
    );
}

#[test]
fn kernel_pathscore_matches_oracle_two_member_multi_account() {
    let mut per_account = std::collections::BTreeMap::new();
    per_account.insert(
        AccountId::new(),
        AccountHoldings {
            balance: domain::currency::Currency::new(Decimal::from(600_000)),
            lots: Vec::new(),
        },
    );
    per_account.insert(
        AccountId::new(),
        AccountHoldings {
            balance: domain::currency::Currency::new(Decimal::from(400_000)),
            lots: Vec::new(),
        },
    );
    let portfolio = PortfolioState::from_holdings(&Holdings { per_account });
    assert_kernel_matches_oracle("kernel_two_member.yaml", portfolio, "two-member/2-acct");
}
