//! `ChainedRewriter` — sequential composition of two sim
//! [`ActionRewriter`]s into one (merrillfront-9zk.55).
//!
//! The sim runner takes exactly one `&mut R: ActionRewriter` per path
//! ([`sim::MCRunner::run_path_with_rewriter`]). To run a withdrawal
//! sequencer *and* the tax-settlement debit on the same path we compose
//! them here rather than teaching the runner about multiple rewriters
//! (sim stays tax-blind — ADR 0034).
//!
//! Composition order is left-to-right: `rewrite` applies `first`, then
//! feeds the result to `second`. For the tax stack the intended order is
//! `ChainedRewriter::new(SequencerRewriter<W>, TaxSettlementRewriter)`:
//!
//! 1. `SequencerRewriter<W>` reorders the strategy's withdrawal
//!    attribution (tax-efficient drainage).
//! 2. `TaxSettlementRewriter` reads the same `SimView` and, on a December
//!    turn, appends a cash-first tax-debit withdrawal.
//!
//! Both implementors only *read* `SimView` (the trait contract), so the
//! second sees the same live state as the first; the only thing that
//! changes between them is the action list, which is exactly what
//! `ChainedRewriter` threads through. Each inner rewriter keeps its own
//! `&mut self` state across turns.

use domain::time::Timestamp;
use sim::{Action, ActionRewriter, SimView};

impl<W, R> sim::runner::checkpoint::CheckpointRewriter
    for ChainedRewriter<crate::SequencerRewriter<W>, R>
where
    W: crate::sequencing::WithdrawalSequencer + serde::Serialize,
    R: sim::runner::checkpoint::CheckpointRewriter,
{
    type Archive = (crate::rewriter::archive::Archive, R::Archive);
    fn capture(
        &self,
        context: &sim::runner::checkpoint::Context<'_>,
    ) -> Result<Self::Archive, String> {
        Ok((self.first.capture(context)?, self.second.capture(context)?))
    }
    fn restore(
        &mut self,
        saved: &Self::Archive,
        log: &events::EventLog,
        context: &sim::runner::checkpoint::Context<'_>,
    ) -> Result<(), String> {
        // The first component validates immutable balance-only configuration.
        // It performs no mutation, so a rejected second restore leaves the
        // complete chain unchanged. Do not generalize this to mutable pairs.
        self.first.validate_archive(&saved.0)?;
        self.second.restore(&saved.1, log, context)
    }
}

/// Sequential composition of two [`ActionRewriter`]s. `rewrite` runs
/// `first` then `second`; the `&mut` borrow of each is held for the
/// lifetime of the `ChainedRewriter`, so stateful inner rewriters fold
/// across turns exactly as they would standalone.
pub struct ChainedRewriter<A: ActionRewriter, B: ActionRewriter> {
    first: A,
    second: B,
}

impl<A: ActionRewriter, B: ActionRewriter> ChainedRewriter<A, B> {
    /// Compose `first` then `second`.
    pub fn new(first: A, second: B) -> Self {
        Self { first, second }
    }

    /// Borrow the first (left) rewriter — lets tests inspect a wrapped
    /// sequencer's recorded state after a run.
    pub fn first(&self) -> &A {
        &self.first
    }

    /// Borrow the second (right) rewriter — lets tests inspect a wrapped
    /// rewriter's state after a run.
    pub fn second(&self) -> &B {
        &self.second
    }
}

impl<A: ActionRewriter, B: ActionRewriter> ActionRewriter for ChainedRewriter<A, B> {
    fn canadian_loss_policy(&self) -> Option<&dyn sim::portfolio_state::CanadianLossPolicy> {
        let first = self.first.canadian_loss_policy();
        let second = self.second.canadian_loss_policy();
        assert!(
            first.is_none() || second.is_none(),
            "two Canadian finalization authorities in one rewriter chain"
        );
        first.or(second)
    }
    fn needs_cashflow_prices(&self) -> bool {
        self.first.needs_cashflow_prices() || self.second.needs_cashflow_prices()
    }

    fn project_tax(
        &mut self,
        view: &SimView<'_>,
        now: Timestamp,
    ) -> Option<sim::tax_state::TaxForecast> {
        let first = self.first.project_tax(view, now);
        let second = self.second.project_tax(view, now);
        assert!(
            first.is_none() || second.is_none(),
            "two tax forecast authorities in one rewriter chain"
        );
        first.or(second)
    }
    fn rewrite(&mut self, actions: Vec<Action>, view: &SimView<'_>, now: Timestamp) -> Vec<Action> {
        let after_first = self.first.rewrite(actions, view, now);
        self.second.rewrite(after_first, view, now)
    }
}
