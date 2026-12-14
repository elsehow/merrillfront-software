//! Type erasure at runtime-selected CLI boundaries. The concrete component
//! still owns decoding, validation and atomic restore; there is no financial
//! state interpretation in this adapter.
use super::*;

impl<R: CheckpointRewriter + ?Sized> CheckpointRewriter for Box<R> {
    type Archive = R::Archive;
    fn capture(&self, context: &Context<'_>) -> Result<Self::Archive, String> {
        (**self).capture(context)
    }
    fn restore(
        &mut self,
        saved: &Self::Archive,
        log: &EventLog,
        context: &Context<'_>,
    ) -> Result<(), String> {
        (**self).restore(saved, log, context)
    }
}

pub struct ErasedRewriter<R>(pub R);
impl<R: ActionRewriter> ActionRewriter for ErasedRewriter<R> {
    fn needs_cashflow_prices(&self) -> bool {
        self.0.needs_cashflow_prices()
    }
    fn project_tax(
        &mut self,
        view: &SimView<'_>,
        now: Timestamp,
    ) -> Result<Option<crate::tax_state::TaxForecast>, crate::Refused> {
        self.0.project_tax(view, now)
    }
    fn rewrite(
        &mut self,
        actions: Vec<crate::Action>,
        view: &SimView<'_>,
        now: Timestamp,
    ) -> Vec<crate::Action> {
        self.0.rewrite(actions, view, now)
    }
    fn settle(
        &mut self,
        actions: Vec<crate::Action>,
        view: &SimView<'_>,
        now: Timestamp,
    ) -> Result<Vec<crate::Action>, crate::Refused> {
        self.0.settle(actions, view, now)
    }
}
impl<R: CheckpointRewriter> CheckpointRewriter for ErasedRewriter<R> {
    type Archive = serde_json::Value;
    fn capture(&self, context: &Context<'_>) -> Result<Self::Archive, String> {
        let saved = self.0.capture(context)?;
        serde_json::to_value(saved).map_err(|e| e.to_string())
    }
    fn restore(
        &mut self,
        saved: &Self::Archive,
        log: &EventLog,
        context: &Context<'_>,
    ) -> Result<(), String> {
        let saved = serde_json::from_value(saved.clone()).map_err(|e| e.to_string())?;
        self.0.restore(&saved, log, context)
    }
}
