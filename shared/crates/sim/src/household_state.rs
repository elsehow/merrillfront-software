//! `HouseholdSnapshot` — live state composing plan's
//! `HouseholdProjection` and `PersonProjection`. Owned by `MCRunner`
//! and exposed via `SimView::household()`.
//!
//! Phase 3 task 5.5 added this alongside the existing market / portfolio /
//! cashflow / preference live states (ADR 0004 D7 amendment from 5-arg
//! → 7-arg `SimView::new`; bumped to 8-arg in merrillfront-3tw task 14
//! for the `TaxState` slot).
//!
//! Consumers:
//!   - `MortalitySampler` (Task 6): reads `alive_member_ids()`, `sex_of()`,
//!     `age_at()`, `id()` at `init_path` to pre-draw deaths per member.
//!   - `score_path` (Task 8): reads `n_alive_members()` to detect household-end
//!     in MC paths.
//!
//! Per arch §263 + ADR 0003: stochastic state lives in `PathState`, not
//! here — `HouseholdSnapshot` is plain projected state that updates
//! deterministically from envelopes.

use domain::id::{HouseholdId, MemberId};
use domain::time::Date;
use events::{EventEnvelope, Projection};
use plan::{Household, HouseholdProjection, Person, PersonProjection, PlanProjectionError};
use std::collections::HashMap;

/// Live household state for a single MC path.
///
/// Holds the household struct (`None` until `Founded`) and a per-member
/// `Person` map. `fold` updates both via plan's projections; `from_log`
/// builds the snapshot by replaying all envelopes in a prior log.
#[derive(Debug, Clone, Default)]
pub struct HouseholdSnapshot {
    household: Option<Household>,
    people: HashMap<MemberId, Person>,
}

impl HouseholdSnapshot {
    /// Empty snapshot — no household founded, no people. Used as the
    /// initial state when the runner starts from an empty prior log
    /// (Phase 1 / 2 fixture pattern).
    pub fn empty() -> Self {
        Self::default()
    }

    /// Build a snapshot by replaying every envelope in `log`.
    pub fn from_log(log: &events::EventLog) -> Result<Self, PlanProjectionError> {
        let mut s = Self::empty();
        for env in log.iter() {
            s.fold(env)?;
        }
        Ok(s)
    }

    /// Fold a single envelope into the live state. Dispatches the
    /// envelope through both projections (HouseholdProjection for
    /// member tracking, PersonProjection for Person attributes
    /// including `sex`); each ignores variants outside its family.
    pub fn fold(&mut self, env: &EventEnvelope) -> Result<(), PlanProjectionError> {
        HouseholdProjection.apply(&mut self.household, env)?;
        PersonProjection.apply(&mut self.people, env)?;
        Ok(())
    }

    /// Household id (post-`Founded`). `None` if no `Founded` event has
    /// been folded yet.
    pub fn id(&self) -> Option<HouseholdId> {
        self.household.as_ref().map(|h| h.id)
    }

    /// Currently alive member ids (`exited_at.is_none()`).
    /// For prior-info reads that must be invariant under simulated
    /// mortality, use `all_member_ids()` instead.
    pub fn alive_member_ids(&self) -> impl Iterator<Item = MemberId> + '_ {
        self.household
            .iter()
            .flat_map(|h| h.members.values().filter(|m| m.exited_at.is_none()))
            .map(|m| m.member)
    }

    /// All members ever in the household, including deceased.
    /// Prior-info reads that must be invariant under simulated mortality
    /// should use this iterator, NOT `alive_member_ids()` which filters
    /// by `exited_at.is_none()`.
    pub fn all_member_ids(&self) -> impl Iterator<Item = MemberId> + '_ {
        self.people.keys().copied()
    }

    /// Date-of-birth of a member. `None` if the member is unknown.
    /// Persists across simulated death (reads from the `Person` map,
    /// which is keyed by Birthed events and never has entries removed).
    /// Use to distinguish "not yet born at time t" from "age 0 at time t"
    /// — `age_at()` saturates to 0 for `at < dob`, which is lossy.
    pub fn dob_of(&self, member: MemberId) -> Option<Date> {
        self.people.get(&member).map(|p| p.dob)
    }
}

#[cfg(test)]
mod tests {}
