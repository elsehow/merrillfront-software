//! Large-N runner + per-path event audits over the joint chain.

use scoring::{PathScore, PolicyScore, run_experiment_with_paths};
use sim::PortfolioState;
use sim::joint_mc::JointMCSamplerChain;
use sim::runner::MCRunner;
use sim::strategy::Strategy;

use crate::households::SalariedHousehold;
use crate::time::horizon_turns;
use crate::{INITIAL_BALANCE, N_SEEDS, STOCK_FRACTION, TAIL_ALPHA};

/// Run the full N-seed experiment for a chain + strategy on the salaried
/// household at the DEFAULT accumulation balance, returning the `PolicyScore`
/// AND the per-seed `PathScore`s (so callers can compute medians/quantiles).
/// Hard-bound to the harness `HORIZON`/`START` (via `horizon_turns`); tests
/// running a different horizon must build their strategies on the
/// parameterized `tpaw_with`/`spaw_with` cores and drive the runner directly.
pub fn run_policy<St: Strategy + Sync>(
    chain: JointMCSamplerChain,
    strategy: St,
    hh: &SalariedHousehold,
) -> (PolicyScore, Vec<(u64, PathScore)>) {
    run_policy_with_balance(chain, strategy, hh, INITIAL_BALANCE)
}

/// As [`run_policy`] but with an explicit initial balance (the income-dependent
/// retired fixture uses a modest balance so income loss bites).
pub fn run_policy_with_balance<St: Strategy + Sync>(
    chain: JointMCSamplerChain,
    strategy: St,
    hh: &SalariedHousehold,
    balance: f64,
) -> (PolicyScore, Vec<(u64, PathScore)>) {
    let runner = MCRunner::with_strategy_and_portfolio(
        chain,
        strategy,
        horizon_turns(),
        PortfolioState::new(balance, STOCK_FRACTION as f32),
    );
    let seeds: Vec<u64> = (1..=N_SEEDS).collect();
    run_experiment_with_paths(&runner, &hh.log, &seeds, TAIL_ALPHA)
}

/// Run a single path and count hazard-emitted events in its log. Pure read; the
/// runner is deterministic in `(prior, seed)`.
pub fn count_hazard_events<St: Strategy + Sync>(
    chain: JointMCSamplerChain,
    strategy: St,
    hh: &SalariedHousehold,
    balance: f64,
    seed: u64,
) -> crate::audit::HazardEventCounts {
    let runner = MCRunner::with_strategy_and_portfolio(
        chain,
        strategy,
        horizon_turns(),
        PortfolioState::new(balance, STOCK_FRACTION as f32),
    );
    let result = runner.run_path(&hh.log, seed);
    let mut c = crate::audit::HazardEventCounts::default();
    for env in result.log.iter() {
        match env.variant.as_str() {
            "CashflowEvent::RecurringExpenseStarted" => c.care_expense += 1,
            "CashflowEvent::RecurringIncomeModified" => c.income_modified += 1,
            "CashflowEvent::RecurringIncomeStopped" => c.income_stopped += 1,
            plan::codec::household::MEMBER_DECEASED_VARIANT => c.member_deceased += 1,
            _ => {}
        }
    }
    c
}
