//! `build_event` + `build_person_event` — test ergonomics helpers that
//! encode a typed event into an `EventEnvelope`.
//!
//! Production code calls the codec's `encode` directly; these helpers are a
//! one-liner shortcut for tests where every call site has the same shape:
//! "encode this typed event with these timing + actor inputs". They live in
//! the public API so consumer crates can reuse them in their own tests.
//!
//! `recorded_at` is *not* a parameter — it defaults to `occurred_at`. Tests
//! that need to exercise bi-temporal divergence should call
//! `codec::*::encode` directly.

use crate::codec;
use crate::events::{HouseholdEvent, PersonEvent};
use domain::id::EventId;
use domain::time::Timestamp;
use events::{Actor, EventEnvelope};

/// Encode a `HouseholdEvent` into an envelope with sensible defaults
/// (`recorded_at = occurred_at`).
pub fn build_event(
    event: &HouseholdEvent,
    id: EventId,
    occurred_at: Timestamp,
    actor: Actor,
) -> EventEnvelope {
    codec::household::encode(event, id, occurred_at, occurred_at, actor)
}

/// Encode a `PersonEvent` into an envelope with sensible defaults
/// (`recorded_at = occurred_at`).
pub fn build_person_event(
    event: &PersonEvent,
    id: EventId,
    occurred_at: Timestamp,
    actor: Actor,
) -> EventEnvelope {
    codec::person::encode(event, id, occurred_at, occurred_at, actor)
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::id::{HouseholdId, MemberId};
    use domain::time::Date;
    use events::SystemActor;

    #[test]
    fn build_event_sets_recorded_to_occurred() {
        let occ = Timestamp::from_date(Date::from_ymd(2026, 5, 10).unwrap());
        let env = build_event(
            &HouseholdEvent::Founded {
                id: HouseholdId::new(),
                founding_member: MemberId::new(),
            },
            EventId::new(),
            occ,
            Actor::System(SystemActor::InitialPlanIngest),
        );
        assert_eq!(env.recorded_at, occ);
        assert_eq!(env.occurred_at, occ);
    }
}
