//! Top-level entry — `run_experiment` on `MCRunner`.
//!
//! Runs N MC paths, scores each via `score_path`, aggregates the per-path
//! PathScores into a `PolicyScore` via `aggregate`. The single chokepoint
//! between the runner/sim layer and the leximin scoring reducer (Phase 4's BO
//! optimizer was retired per ADR 0082).
//!
//! Per docs/architecture/decisions/0009-scoring-layer.md.

use crate::policy_score::{PolicyScore, aggregate};
use crate::score::{PathScore, score_path};
use events::EventLog;
use rayon::prelude::*;
use sim::runner::{CompletedPathScratch, MCRunner};
use sim::sampler_chain::SamplerChain;
use sim::strategy::Strategy;

/// Run a full experiment: N paths × scoring × aggregation.
///
/// Each seed runs an independent MC path; the resulting `PathResult` is scored
/// via `score_path(&view)`; the PathScores are folded into a `PolicyScore`.
///
/// `tail_alpha` parameterizes the R-U Expected Shortfall on the per-path
/// essential-shortfall sequence.
///
/// Per-path scratch is allocated inside the parallel closure so each rayon
/// worker owns its own buffer.
///
/// # Panics
/// - if `seeds` is empty (the aggregator panics on no paths).
pub fn run_experiment<C: SamplerChain + Sync, St: Strategy + Sync>(
    runner: &MCRunner<C, St>,
    prior: &EventLog,
    seeds: &[u64],
    tail_alpha: f64,
) -> PolicyScore {
    run_experiment_with_paths(runner, prior, seeds, tail_alpha).0
}

/// Same as [`run_experiment`] but also returns the per-path `PathScore`s.
/// Used by diagnostic / introspection consumers (e.g., the `finplan score
/// --emit-per-path` flag) that need to see the underlying distribution
/// rather than just the aggregate.
///
/// `par_iter().map().collect()` preserves input order — `path_scores[i]`
/// always corresponds to `seeds[i]`, regardless of rayon thread scheduling.
///
/// # Panics
/// - if `seeds` is empty.
pub fn run_experiment_with_paths<C: SamplerChain + Sync, St: Strategy + Sync>(
    runner: &MCRunner<C, St>,
    prior: &EventLog,
    seeds: &[u64],
    tail_alpha: f64,
) -> (PolicyScore, Vec<(u64, PathScore)>) {
    assert!(
        !seeds.is_empty(),
        "run_experiment: cannot run zero-seed experiment"
    );

    let path_scores: Vec<(u64, PathScore)> = seeds
        .par_iter()
        .map(|&seed| {
            let mut scratch = CompletedPathScratch::new();
            let result = runner.run_path(prior, seed);
            let view = runner.view_for_completed_path(&result, &mut scratch);
            let score = score_path(&view);
            (seed, score)
        })
        .collect();

    let policy = aggregate(&path_scores, tail_alpha);
    (policy, path_scores)
}

/// Kernel variant of [`run_experiment_with_paths`] (ADR 0073, bead ve50):
/// executes each path on the log-free [`KernelRunner`] against pre-captured
/// drivers and scores through the same `completed_path_view` + `score_path`
/// seam as the oracle. Drivers carry their seeds; ordering of the returned
/// collections follows `drivers`.
pub fn run_experiment_kernel<St: Strategy + Sync>(
    runner: &sim::kernel::KernelRunner<St>,
    prior: &EventLog,
    drivers: &[&sim::FrozenDriver],
    tail_alpha: f64,
) -> (PolicyScore, Vec<(u64, PathScore)>) {
    assert!(
        !drivers.is_empty(),
        "run_experiment_kernel: cannot run zero-driver experiment"
    );

    let path_scores: Vec<(u64, PathScore)> = drivers
        .par_iter()
        .map(|driver| {
            let mut scratch = CompletedPathScratch::new();
            let result = runner.run_path(prior, driver);
            let view = sim::runner::completed_path_view(&result, runner.horizon(), &mut scratch);
            let score = score_path(&view);
            (driver.seed, score)
        })
        .collect();

    let policy = aggregate(&path_scores, tail_alpha);
    (policy, path_scores)
}

/// Tax-aware kernel variant of [`run_experiment_with_rewriter`] (ADR 0073,
/// kernel v2c): each driver runs through
/// [`sim::kernel::KernelRunner::run_path_with_rewriter`] with a FRESH
/// rewriter from `make_rewriter`, then `extract(&result)` folds the
/// completed path's synthesized log (which is tax-complete — the kernel v2
/// contract) exactly as the oracle variant does. `scoring` stays tax-blind:
/// rewriter and payload types are generic.
pub fn run_experiment_kernel_with_rewriter<St, R, MkR, X, T>(
    runner: &sim::kernel::KernelRunner<St>,
    prior: &EventLog,
    drivers: &[&sim::FrozenDriver],
    tail_alpha: f64,
    make_rewriter: MkR,
    extract: X,
) -> (PolicyScore, Vec<(u64, PathScore)>, Vec<T>)
where
    St: Strategy + Sync,
    R: sim::ActionRewriter,
    MkR: Fn() -> R + Sync,
    X: Fn(&sim::runner::PathResult) -> T + Sync,
    T: Send,
{
    assert!(
        !drivers.is_empty(),
        "run_experiment_kernel_with_rewriter: cannot run zero-driver experiment"
    );

    let mut combined: Vec<(u64, PathScore, T)> = drivers
        .par_iter()
        .map(|driver| {
            let mut scratch = CompletedPathScratch::new();
            let mut rewriter = make_rewriter();
            let result = runner.run_path_with_rewriter(prior, driver, &mut rewriter);
            let extra = extract(&result);
            let view = sim::runner::completed_path_view(&result, runner.horizon(), &mut scratch);
            let score = score_path(&view);
            (driver.seed, score, extra)
        })
        .collect();

    let mut path_scores: Vec<(u64, PathScore)> = Vec::with_capacity(combined.len());
    let mut extras: Vec<T> = Vec::with_capacity(combined.len());
    for (seed, score, extra) in combined.drain(..) {
        path_scores.push((seed, score));
        extras.push(extra);
    }

    let policy = aggregate(&path_scores, tail_alpha);
    (policy, path_scores, extras)
}

/// Tax-aware variant of [`run_experiment_with_paths`] that threads an
/// `ActionRewriter` through each MC path and applies a per-path
/// `extract` closure to the completed [`PathResult`].
///
/// This is the seam for end-to-end tax-aware scoring (merrillfront-9zk.56)
/// while keeping `scoring` tax-blind: the rewriter type `R` and the
/// extracted payload `T` are both generic, so the only thing `scoring`
/// knows is "run a rewriter, hand the completed path's `PathResult` to a
/// closure, collect whatever it returns". The CLI supplies the
/// `tax-optimize` rewriter chain and a `tax`-aware extractor; `scoring`
/// gains no dependency on either.
///
/// Each path:
/// 1. builds a FRESH rewriter via `make_rewriter()` (rewriters are
///    stateful `&mut` — they fold per-turn state across the path, so a
///    new one is required per path),
/// 2. runs the path via [`MCRunner::run_path_with_rewriter`],
/// 3. runs `extract(&result)` on the completed [`PathResult`] (this is
///    where the CLI re-folds the path's `CashflowEvent`s into a tax bill),
/// 4. scores the path via the same `score_path` path as the tax-blind
///    entry points.
///
/// Returns `(PolicyScore, Vec<(seed, PathScore)>, Vec<T>)` — the
/// per-path `PathScore`s subsume `--emit_per_path`, and the `Vec<T>`
/// carries the per-path extracted payloads in seed order.
///
/// `par_iter().map().collect()` preserves input order, so all three
/// returned collections are aligned with `seeds`.
///
/// # Panics
/// - if `seeds` is empty (the aggregator panics on no paths).
pub fn run_experiment_with_rewriter<C, St, R, MkR, X, T>(
    runner: &MCRunner<C, St>,
    prior: &EventLog,
    seeds: &[u64],
    tail_alpha: f64,
    make_rewriter: MkR,
    extract: X,
) -> (PolicyScore, Vec<(u64, PathScore)>, Vec<T>)
where
    C: SamplerChain + Sync,
    St: Strategy + Sync,
    R: sim::ActionRewriter,
    MkR: Fn() -> R + Sync,
    X: Fn(&sim::runner::PathResult) -> T + Sync,
    T: Send,
{
    assert!(
        !seeds.is_empty(),
        "run_experiment_with_rewriter: cannot run zero-seed experiment"
    );

    let mut combined: Vec<(u64, PathScore, T)> = seeds
        .par_iter()
        .map(|&seed| {
            let mut scratch = CompletedPathScratch::new();
            let mut rewriter = make_rewriter();
            let result = runner.run_path_with_rewriter(prior, seed, &mut rewriter);
            let extra = extract(&result);
            let view = runner.view_for_completed_path(&result, &mut scratch);
            let score = score_path(&view);
            (seed, score, extra)
        })
        .collect();

    // Split into the three return vectors, preserving seed order.
    let mut path_scores: Vec<(u64, PathScore)> = Vec::with_capacity(combined.len());
    let mut extras: Vec<T> = Vec::with_capacity(combined.len());
    for (seed, score, extra) in combined.drain(..) {
        path_scores.push((seed, score));
        extras.push(extra);
    }

    let policy = aggregate(&path_scores, tail_alpha);
    (policy, path_scores, extras)
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::country::CountryCode;
    use domain::id::{EventId, HouseholdId, MemberId};
    use domain::sex::Sex;
    use domain::time::{Date, Timestamp};
    use events::{Actor, SystemActor};
    use plan::{HouseholdEvent, PersonEvent, build_event, build_person_event};
    use sim::mock::MockSampler;
    use test_support::monthly_turns;

    /// Builds a minimal prior log: one founded household, one Birthed
    /// member, and nothing else. Returns the log so the test can pass
    /// it into the runner as the prior.
    fn minimal_prior() -> (EventLog, HouseholdId, MemberId) {
        let mut log = EventLog::in_memory();
        let actor = Actor::System(SystemActor::InitialPlanIngest);
        let founding_ts = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let hh = HouseholdId::new();
        let alice = MemberId::new();
        log.append(build_event(
            &HouseholdEvent::Founded {
                id: hh,
                founding_member: alice,
            },
            EventId::new(),
            founding_ts,
            actor.clone(),
        ))
        .unwrap();
        log.append(build_person_event(
            &PersonEvent::Birthed {
                id: alice,
                dob: Date::from_ymd(1960, 1, 1).unwrap(),
                citizenship: vec![CountryCode::CA],
                sex: Sex::Female,
            },
            EventId::new(),
            founding_ts,
            actor,
        ))
        .unwrap();
        (log, hh, alice)
    }

    #[test]
    fn smoke_yields_finite_policy_score() {
        // No-op sampler + NoStrategy → no actions, no withdrawals
        // emitted during the path. Household survives the horizon
        // (no MemberDeceased emissions). With an empty plan (no
        // essential expenses scheduled), per-Phase-4-Task-0 semantics
        // give zero essential_shortfall.
        let sampler = MockSampler::new(vec![]);
        let turns = monthly_turns((2026, 1), 12);
        let runner = MCRunner::new(sampler, turns);
        let (prior, _, _) = minimal_prior();

        let seeds: Vec<u64> = (1..=8).collect();

        let policy = run_experiment(&runner, &prior, &seeds, 0.25);
        assert_eq!(policy.n_paths, 8);
        assert_eq!(policy.tail_alpha, 0.25);
        assert!(policy.ess_es.is_finite());
        // Empty plan → no essential targets → no shortfall on any path.
        assert!(
            policy.ess_es.abs() < 0.01,
            "ess_es should be 0 with no essential expenses scheduled"
        );
        // ceil(8 · 0.25) = 2 worst seeds.
        assert_eq!(policy.worst_seeds.len(), 2);
    }

    /// `run_experiment_with_rewriter` with an `IdentityRewriter` factory
    /// must produce a `PolicyScore` byte-identical to `run_experiment` on
    /// the same inputs (the identity rewriter is the no-op `run_path`
    /// uses internally), and must invoke `extract` exactly once per seed.
    #[test]
    fn with_rewriter_identity_matches_run_experiment() {
        use std::sync::atomic::{AtomicUsize, Ordering};

        let sampler = MockSampler::new(vec![]);
        let turns = monthly_turns((2026, 1), 12);
        let runner = MCRunner::new(sampler, turns);
        let (prior, _, _) = minimal_prior();
        let seeds: Vec<u64> = (1..=8).collect();

        let baseline = run_experiment(&runner, &prior, &seeds, 0.25);

        let extract_calls = AtomicUsize::new(0);
        let (policy, path_scores, extras) = run_experiment_with_rewriter(
            &runner,
            &prior,
            &seeds,
            0.25,
            || sim::IdentityRewriter,
            |_result| {
                extract_calls.fetch_add(1, Ordering::Relaxed);
                1usize
            },
        );

        assert_eq!(
            policy, baseline,
            "identity-rewriter PolicyScore must equal run_experiment's"
        );
        assert_eq!(path_scores.len(), seeds.len());
        // extract invoked once per seed.
        assert_eq!(extract_calls.load(Ordering::Relaxed), seeds.len());
        assert_eq!(extras.iter().sum::<usize>(), seeds.len());
        // Returned vectors aligned with seed order.
        for (i, &seed) in seeds.iter().enumerate() {
            assert_eq!(path_scores[i].0, seed);
        }
    }

    #[test]
    #[should_panic(expected = "cannot run zero-seed experiment")]
    fn run_experiment_panics_on_empty_seeds() {
        let sampler = MockSampler::new(vec![]);
        let turns = monthly_turns((2026, 1), 6);
        let runner = MCRunner::new(sampler, turns);
        let (prior, _, _) = minimal_prior();
        run_experiment(&runner, &prior, &[], 0.1);
    }

    /// v1.0.4 Phase C path-parallelism determinism: `par_iter().collect()`
    /// preserves seed order across rayon thread scheduling, AND two
    /// independent runs against the same fixture produce byte-identical
    /// `path_scores` + `PolicyScore`. Load-bearing for golden-test
    /// stability after the par_iter swap.
    #[test]
    fn par_iter_preserves_seed_order_and_path_scores() {
        let sampler = MockSampler::new(vec![]);
        let turns = monthly_turns((2026, 1), 12);
        let runner = MCRunner::new(sampler, turns);
        let (prior, _, _) = minimal_prior();
        // Use a non-trivial seed count so any work-stealing reorder is
        // detectable in the assertion.
        let seeds: Vec<u64> = (1..=32).collect();

        let (policy_a, paths_a) = run_experiment_with_paths(&runner, &prior, &seeds, 0.1);
        let (policy_b, paths_b) = run_experiment_with_paths(&runner, &prior, &seeds, 0.1);

        // Run-to-run determinism: identical outputs.
        assert_eq!(
            paths_a, paths_b,
            "two runs of run_experiment_with_paths must produce identical path_scores"
        );
        assert_eq!(
            policy_a, policy_b,
            "two runs must produce identical PolicyScore"
        );

        // Order preservation: path_scores[i].0 == seeds[i] for every i.
        for (i, &seed) in seeds.iter().enumerate() {
            assert_eq!(
                paths_a[i].0, seed,
                "par_iter().collect() must preserve input order: paths_a[{i}].0 = {} but seeds[{i}] = {}",
                paths_a[i].0, seed
            );
        }
    }
}
