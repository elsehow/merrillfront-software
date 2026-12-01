//! Transport one admitted authority through the ordinary tax factory. Evidence
//! and basis resolution stay in that authority; accounting stays in the runner.
use super::ScoreArgs;
use sim::{Action, ActionRewriter, SimView, portfolio_state::CanadianLossPolicy};
use std::sync::Arc;

pub(super) type Shared = Arc<dyn CanadianLossPolicy + Send + Sync>;

pub(super) fn validate(args: &ScoreArgs) -> anyhow::Result<()> {
    let supplied = args.canadian_loss_policy.as_ref().map(|p| p.identity());
    let expected = args
        .pooled_openings
        .as_ref()
        .and_then(|p| p.executed().canadian_loss_policy.as_deref());
    anyhow::ensure!(
        supplied == expected,
        "Canadian finalization authority differs from bound opening custody"
    );
    if let Some(identity) = supplied {
        anyhow::ensure!(
            identity.len() == 64 && identity.bytes().all(|c| c.is_ascii_hexdigit()),
            "Canadian finalization authority needs its bound SHA-256"
        );
    }
    Ok(())
}

pub(super) struct Rewriter<R: ActionRewriter> {
    inner: R,
    authority: Shared,
}

impl<R: ActionRewriter> Rewriter<R> {
    pub(super) fn new(inner: R, authority: Shared) -> Self {
        assert!(
            inner.canadian_loss_policy().is_none(),
            "two Canadian finalization authorities"
        );
        Self { inner, authority }
    }
}

impl<R: ActionRewriter> ActionRewriter for Rewriter<R> {
    fn canadian_loss_policy(&self) -> Option<&dyn CanadianLossPolicy> {
        Some(self.authority.as_ref())
    }
    fn needs_cashflow_prices(&self) -> bool {
        self.inner.needs_cashflow_prices()
    }
    fn project_tax(
        &mut self,
        view: &SimView<'_>,
        now: domain::time::Timestamp,
    ) -> Option<sim::tax_state::TaxForecast> {
        self.inner.project_tax(view, now)
    }
    fn rewrite(
        &mut self,
        actions: Vec<Action>,
        view: &SimView<'_>,
        now: domain::time::Timestamp,
    ) -> Vec<Action> {
        self.inner.rewrite(actions, view, now)
    }
}

impl<R: sim::runner::checkpoint::CheckpointRewriter> sim::runner::checkpoint::CheckpointRewriter
    for Rewriter<R>
{
    type Archive = (String, R::Archive);
    fn capture(
        &self,
        context: &sim::runner::checkpoint::Context<'_>,
    ) -> Result<Self::Archive, String> {
        Ok((
            self.authority.identity().into(),
            self.inner.capture(context)?,
        ))
    }
    fn restore(
        &mut self,
        saved: &Self::Archive,
        log: &events::EventLog,
        context: &sim::runner::checkpoint::Context<'_>,
    ) -> Result<(), String> {
        if saved.0 != self.authority.identity() {
            return Err("checkpoint Canadian finalization authority differs".into());
        }
        self.inner.restore(&saved.1, log, context)
    }
}

#[cfg(test)]
mod tests;
