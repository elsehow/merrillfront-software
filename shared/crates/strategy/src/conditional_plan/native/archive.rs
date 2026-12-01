//! Policy state at a settled decision boundary. The complete continuation must
//! also bind portfolio, tax rewriter, observed history and runner clocks.
//! This component alone admits no date refresh or new policy.
use super::*;
use serde::{Deserialize, Serialize};

impl sim::runner::checkpoint::CheckpointStrategy for NativePolicy<'_> {
    type Archive = Archive;
    fn capture(
        &self,
        state: &std::cell::RefCell<NativeState>,
        portfolio: &PortfolioState,
        context: &sim::runner::checkpoint::Context<'_>,
    ) -> Result<Archive, String> {
        let saved = self
            .archive_state(&state.borrow(), portfolio, context.binding)
            .map_err(|e| e.to_string())?;
        self.validate_runner_boundary(&saved, context)?;
        Ok(saved)
    }
    fn restore(
        &self,
        saved: &Archive,
        portfolio: &PortfolioState,
        context: &sim::runner::checkpoint::Context<'_>,
    ) -> Result<std::cell::RefCell<NativeState>, String> {
        self.validate_runner_boundary(saved, context)?;
        self.restore_state(saved, portfolio, context.binding)
            .map(std::cell::RefCell::new)
            .map_err(|e| e.to_string())
    }
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Archive {
    schema_version: u32,
    continuation_binding: String,
    start: Timestamp,
    policy: super::super::schedule::archive::Archive,
    residence: Option<ResidenceArchive>,
}
fn valid_binding(binding: &str) -> bool {
    binding.len() == 64 && binding.bytes().all(|c| c.is_ascii_hexdigit())
}
impl NativePolicy<'_> {
    fn validate_runner_boundary(
        &self,
        saved: &Archive,
        context: &sim::runner::checkpoint::Context<'_>,
    ) -> Result<(), String> {
        if context.last_turn.is_some_and(|t| t < self.start) {
            return Err("native checkpoint precedes the policy origin".into());
        }
        let month = |t: Timestamp| t.months_since(self.start) as usize;
        let actual = saved.policy.last_month();
        if actual != context.last_turn.map(month)
            && !(context.terminated && actual == context.previous_turn.map(month))
        {
            return Err("native policy cursor differs from the runner boundary".into());
        }
        Ok(())
    }
    /// Binding identifies the unchanged engine, policy and admitted inputs;
    /// archive bytes must additionally be covered by the complete checkpoint.
    pub fn archive_state(
        &self,
        state: &NativeState,
        portfolio: &PortfolioState,
        binding: &str,
    ) -> Result<Archive, PolicyError> {
        if state.pending_decision || state.housing.is_some() {
            return Err(PolicyError(
                "pending native decision is not settled policy state",
            ));
        }
        let saved = Archive {
            schema_version: 1,
            continuation_binding: binding.into(),
            start: self.start,
            policy: state.policy.native_archive()?,
            residence: state.residence.as_ref().map(ResidenceHistory::archive),
        };
        self.restore_state(&saved, portfolio, binding)?;
        Ok(saved)
    }

    pub fn restore_state(
        &self,
        saved: &Archive,
        portfolio: &PortfolioState,
        binding: &str,
    ) -> Result<NativeState, PolicyError> {
        if saved.schema_version != 1
            || !valid_binding(binding)
            || saved.continuation_binding != binding
            || saved.start != self.start
        {
            return Err(PolicyError(
                "archived native policy binding or origin differs",
            ));
        }
        let policy = saved.policy.restore(&self.schedule, &self.reference)?;
        let actual_housing = portfolio.housing_book();
        if self.schedule.has_housing() {
            if actual_housing.and_then(|b| b.last_settled_month()) != saved.policy.last_month() {
                return Err(PolicyError("native housing and decision clocks differ"));
            }
        } else if actual_housing.is_some_and(|b| b.last_settled_month().is_some()) {
            return Err(PolicyError(
                "unconfigured housing state in native continuation",
            ));
        }
        let needs_residence = self
            .housing
            .iter()
            .flatten()
            .any(|h| !h.contracts.is_empty());
        if saved.residence.is_some() != needs_residence {
            return Err(PolicyError("native residence assumption scope changed"));
        }
        let empty = sim::housing_accounting::Book::default();
        let residence = saved
            .residence
            .as_ref()
            .map(|h| h.restore(actual_housing.unwrap_or(&empty)))
            .transpose()
            .map_err(PolicyError)?;
        Ok(NativeState {
            policy,
            pending_decision: false,
            housing: None,
            residence,
        })
    }
}
