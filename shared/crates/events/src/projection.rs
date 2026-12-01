//! `Projection` trait + `project()` helper.
//!
//! A projection is a pure fold over the event log: `state = Σ apply(event)`.
//! Same log can be folded into many states (portfolio, household, tax, …)
//! — see the canonical doc § Event sourcing → Projections.

use crate::envelope::EventEnvelope;
use crate::log::EventLog;
use domain::time::Timestamp;

/// A pure fold from `EventEnvelope` stream into some state type.
///
/// `apply` is called once per event in log order. The trait is intentionally
/// minimal — concrete projections live in domain crates (`portfolio/`,
/// `plan/`, …) and own their own `State` + `Error` types.
pub trait Projection {
    type State: Default;
    type Error: std::error::Error;

    fn apply(&self, state: &mut Self::State, env: &EventEnvelope) -> Result<(), Self::Error>;
}

/// Replay `log` through `projection` and return the resulting state.
///
/// If `until` is `Some(t)`, only events with `occurred_at <= t` are applied
/// — this is the "time-travel" knob for what-if analysis and audit ("show
/// me my net worth as of 2024-12-31"). See `EventLog::iter_until` for why
/// this uses `filter`, not `take_while`.
pub fn project<P: Projection>(
    log: &EventLog,
    projection: &P,
    until: Option<Timestamp>,
) -> Result<P::State, P::Error> {
    let mut state = P::State::default();
    for env in log.iter() {
        if let Some(t) = until {
            if env.occurred_at > t {
                continue;
            }
        }
        projection.apply(&mut state, env)?;
    }
    Ok(state)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::actor::{Actor, SystemActor};
    use domain::id::EventId;
    use domain::time::{Date, Timestamp};

    /// Synthetic projection used purely to exercise the trait + helper
    /// without depending on any payload kind (`plan/` doesn't exist yet).
    struct CounterProjection;

    #[derive(Debug, thiserror::Error)]
    #[error("counter projection cannot fail")]
    struct CounterError;

    impl Projection for CounterProjection {
        type State = usize;
        type Error = CounterError;

        fn apply(&self, state: &mut Self::State, _env: &EventEnvelope) -> Result<(), Self::Error> {
            *state += 1;
            Ok(())
        }
    }

    fn env_at(date: Date) -> EventEnvelope {
        let t = Timestamp::from_date(date);
        EventEnvelope {
            id: EventId::new(),
            occurred_at: t,
            recorded_at: t,
            actor: Actor::System(SystemActor::InitialPlanIngest),
            variant: "Test::Tick".into(),
            schema_version: 1,
            payload: vec![],
        }
    }

    #[test]
    fn project_over_empty_log_returns_default() {
        let log = EventLog::in_memory();
        let count = project(&log, &CounterProjection, None).unwrap();
        assert_eq!(count, 0);
    }

    #[test]
    fn project_applies_events_in_order() {
        let mut log = EventLog::in_memory();
        log.append(env_at(Date::from_ymd(2026, 1, 1).unwrap()))
            .unwrap();
        log.append(env_at(Date::from_ymd(2026, 2, 1).unwrap()))
            .unwrap();
        log.append(env_at(Date::from_ymd(2026, 3, 1).unwrap()))
            .unwrap();

        let count = project(&log, &CounterProjection, None).unwrap();
        assert_eq!(count, 3);
    }

    #[test]
    fn project_with_until_filters_correctly() {
        let mut log = EventLog::in_memory();
        log.append(env_at(Date::from_ymd(2026, 1, 1).unwrap()))
            .unwrap();
        log.append(env_at(Date::from_ymd(2026, 2, 1).unwrap()))
            .unwrap();
        log.append(env_at(Date::from_ymd(2026, 3, 1).unwrap()))
            .unwrap();

        let cutoff = Timestamp::from_date(Date::from_ymd(2026, 2, 1).unwrap());
        let count = project(&log, &CounterProjection, Some(cutoff)).unwrap();
        assert_eq!(count, 2, "events on or before cutoff should be counted");
    }

    #[test]
    fn project_until_includes_back_dated_events_after_break_in_recorded_order() {
        // Append a "future" event before a "past" event — i.e. events are
        // NOT sorted by occurred_at in the log. project() with `until`
        // must still pick up the back-dated past event.
        let mut log = EventLog::in_memory();
        log.append(env_at(Date::from_ymd(2026, 6, 1).unwrap()))
            .unwrap();
        log.append(env_at(Date::from_ymd(2026, 1, 1).unwrap()))
            .unwrap();

        let cutoff = Timestamp::from_date(Date::from_ymd(2026, 3, 1).unwrap());
        let count = project(&log, &CounterProjection, Some(cutoff)).unwrap();
        assert_eq!(
            count, 1,
            "back-dated event after a future-dated one must still be applied"
        );
    }

    #[test]
    fn project_until_none_is_equivalent_to_no_filter() {
        let mut log = EventLog::in_memory();
        log.append(env_at(Date::from_ymd(2026, 1, 1).unwrap()))
            .unwrap();
        log.append(env_at(Date::from_ymd(2099, 1, 1).unwrap()))
            .unwrap();

        let count = project(&log, &CounterProjection, None).unwrap();
        assert_eq!(count, 2);
    }
}
