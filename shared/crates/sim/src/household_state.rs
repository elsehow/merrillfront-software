//! `HouseholdSnapshot` — household state composing plan's `HouseholdProjection`
//! and `PersonProjection`. [`HouseholdSnapshot::from_log`] builds it by replaying
//! the envelopes of a log; it is plain projected state that updates
//! deterministically from envelopes.

use domain::id::MemberId;
use domain::time::Date;
use events::{EventEnvelope, Projection};
use plan::{Household, HouseholdProjection, Person, PersonProjection, PlanProjectionError};
use std::collections::HashMap;

/// Household state at a point in a log.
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
    pub(crate) fn empty() -> Self {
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
    pub(crate) fn fold(&mut self, env: &EventEnvelope) -> Result<(), PlanProjectionError> {
        HouseholdProjection.apply(&mut self.household, env)?;
        PersonProjection.apply(&mut self.people, env)?;
        Ok(())
    }

    /// Currently alive member ids (`exited_at.is_none()`).
    /// For prior-info reads that must be invariant under simulated
    /// mortality, use `all_member_ids()` instead.
    pub(crate) fn alive_member_ids(&self) -> impl Iterator<Item = MemberId> + '_ {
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
