//! `ActionRewriter` — generic per-turn action interception hook.
//!
//! Sim's `MCRunner::run_path_with_rewriter` calls `rewriter.rewrite(...)`
//! between the strategy emitting its `Vec<Action>` and the runner
//! materializing those actions into the event log. The rewriter sees
//! the actions + a `SimView` over current state and returns a (possibly
//! modified) action list. Total per-action semantics (e.g. preserving
//! a withdrawal's total dollar amount) are the rewriter's responsibility.
//!
//! Sim is deliberately ignorant of *why* a rewriter exists. Concrete
//! rewriters live downstream — e.g. `tax-optimize::SequencerRewriter`
//! wraps a `WithdrawalSequencer` to enforce tax-efficient account
//! attribution. Keeping sim tax-blind preserves the "one policy
//! library, many orchestrators" direction in ADR 0034 + the arch doc:
//! the same per-turn rewriter contract is reusable from a future
//! broker-execution path that consumes IBKR data instead of MC samples.

use crate::action::Action;
use crate::view::SimView;
use domain::time::Timestamp;

/// Per-turn action interception contract. Implementors may read but
/// must not mutate `SimView` state. The identity rewrite (returning
/// `actions` unchanged) is the trivial contract; non-identity
/// rewriters are responsible for preserving whatever per-action
/// invariants their domain requires (e.g. preserving a withdrawal's
/// total dollar amount).
///
/// `&mut self` so stateful rewriters can fold prior-turn outputs into
/// their internal state across turns of the same path.
///
/// `now` is the runner's authoritative current-turn cursor (the loop
/// variable `t` from `MCRunner::run_path_with_rewriter`). Rewriters
/// must use this timestamp rather than inferring "now" from the log
/// (e.g. via `max(occurred_at)`) because the prior log may contain
/// future-dated planned cashflow events that would poison any
/// log-derived heuristic.
pub trait ActionRewriter {
    /// Optional read-only accounting authority. The runner applies its admitted
    /// facts at window close BEFORE this turn's decisions or tax forecast.
    fn canadian_loss_policy(&self) -> Option<&dyn crate::portfolio_state::CanadianLossPolicy> {
        None
    }
    /// Accounting can need prices even when every scheduled cashflow is real.
    /// Request the same complete opening-price forecast used by the strategy,
    /// bypassing the cashflow-only empty-series optimization.
    fn needs_cashflow_prices(&self) -> bool {
        false
    }

    /// Optional pre-decision tax forecast, using only information observed so
    /// far and declared future streams. Must not settle or consume loss banks.
    /// Unimplemented backends return None; strategies must opt in explicitly.
    fn project_tax(
        &mut self,
        _view: &SimView<'_>,
        _now: Timestamp,
    ) -> Option<crate::tax_state::TaxForecast> {
        None
    }

    fn rewrite(&mut self, actions: Vec<Action>, view: &SimView<'_>, now: Timestamp) -> Vec<Action>;
}

/// Forward through a boxed trait object. Lets callers that select one of
/// several concrete rewriter types at runtime (e.g. the CLI's
/// `--sequencer` branch choosing between two distinct `ChainedRewriter`
/// instantiations) erase the type to `Box<dyn ActionRewriter>` and still
/// satisfy the `R: ActionRewriter` bound on
/// `MCRunner::run_path_with_rewriter` / `run_experiment_with_rewriter`.
impl<R: ActionRewriter + ?Sized> ActionRewriter for Box<R> {
    fn canadian_loss_policy(&self) -> Option<&dyn crate::portfolio_state::CanadianLossPolicy> {
        (**self).canadian_loss_policy()
    }
    fn needs_cashflow_prices(&self) -> bool {
        (**self).needs_cashflow_prices()
    }

    fn project_tax(
        &mut self,
        view: &SimView<'_>,
        now: Timestamp,
    ) -> Option<crate::tax_state::TaxForecast> {
        (**self).project_tax(view, now)
    }

    fn rewrite(&mut self, actions: Vec<Action>, view: &SimView<'_>, now: Timestamp) -> Vec<Action> {
        (**self).rewrite(actions, view, now)
    }
}

/// No-op rewriter; returns `actions` verbatim. Used as the default
/// for `MCRunner::run_path` to preserve byte-identity with
/// pre-task-42 behavior.
#[derive(Debug, Clone, Copy, Default)]
pub struct IdentityRewriter;

impl ActionRewriter for IdentityRewriter {
    fn rewrite(
        &mut self,
        actions: Vec<Action>,
        _view: &SimView<'_>,
        _now: Timestamp,
    ) -> Vec<Action> {
        actions
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::action::{Action, AllocationDecision};

    #[test]
    fn identity_rewriter_returns_actions_unchanged() {
        // Construct a synthetic SimView via the same path tests in
        // view.rs use; we avoid that here because IdentityRewriter
        // ignores the view, and constructing one requires every live
        // state. Build a minimal action vec, sanity-check the
        // signature compiles, and verify the returned vec is the
        // same length / contents.
        let actions = vec![Action::Allocation(AllocationDecision {
            stock_fraction: 0.6,
            per_account: std::collections::BTreeMap::new(),
        })];
        let mut r = IdentityRewriter;
        // Smoke-call without a view by constructing one inline.
        let log = events::EventLog::in_memory();
        let portfolio = crate::portfolio_state::PortfolioState::default();
        let market = market::MarketState::empty();
        let cashflow = cashflow::CashflowState::empty();
        let preference = preference::PreferenceSnapshot::default();
        let household = crate::household_state::HouseholdSnapshot::empty();
        let tax = crate::tax_state::TaxState::default();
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
        let out = r.rewrite(actions.clone(), &view, domain::time::Timestamp::now());
        assert_eq!(out, actions);
    }
}
