//! `MarketProjection` — latest observed return per symbol.
//!
//! Folds `MarketEvent::ReturnsObserved` events out of an `EventLog`. For
//! each symbol, retains the return value from the event with the highest
//! `occurred_at` (back-dated events with earlier `occurred_at` do NOT
//! overwrite a more-recently-occurring observation — see bi-temporal note
//! in the canonical doc § Events).
//!
//! Implements `events::Projection`, so it composes with the existing
//! `events::project(log, projector, until)` helper for time-travel queries.

use crate::events::MarketEvent;
use domain::rate::ReturnRate;
use domain::symbol::Symbol;
use domain::time::Timestamp;
use events::EventEnvelope;
use std::collections::HashMap;
use std::convert::Infallible;

/// Projected state: for each symbol, the most recent observed return
/// (by `occurred_at`), plus the timestamp of that observation.
#[derive(Debug, Default, Clone)]
pub struct MarketProjection {
    by_symbol: HashMap<Symbol, (Timestamp, ReturnRate)>,
}

impl MarketProjection {
    /// Return the latest observed return for `symbol`, or `None` if the
    /// symbol has no observations in the projected log.
    pub fn latest(&self, symbol: &Symbol) -> Option<ReturnRate> {
        self.by_symbol.get(symbol).map(|(_, r)| *r)
    }

    /// Return the timestamp of the latest observation for `symbol`, or
    /// `None` if no observations exist.
    pub fn latest_at(&self, symbol: &Symbol) -> Option<Timestamp> {
        self.by_symbol.get(symbol).map(|(t, _)| *t)
    }

    /// Number of symbols with at least one observation.
    pub fn symbol_count(&self) -> usize {
        self.by_symbol.len()
    }
}

/// `Projection` impl that folds `MarketEvent::ReturnsObserved` envelopes
/// into a `MarketProjection`. Skips envelopes whose variant isn't a
/// `MarketEvent::` variant (so the projector is safe to apply over a
/// mixed-family log).
pub struct MarketProjector;

impl events::Projection for MarketProjector {
    type State = MarketProjection;
    type Error = Infallible;

    fn apply(&self, state: &mut Self::State, env: &EventEnvelope) -> Result<(), Self::Error> {
        if !env.variant.starts_with("MarketEvent::") {
            return Ok(());
        }
        let Ok(MarketEvent::ReturnsObserved { symbol, return_ }) = crate::codec::decode(env) else {
            // Schema-version or payload-decode failure on a MarketEvent
            // envelope. In v1.0.0 this would indicate a real bug; for the
            // projection's purpose (read-side), skip and continue.
            return Ok(());
        };

        // Bi-temporal correctness: only update if this observation is at
        // least as recent (by `occurred_at`) as what we already have. A
        // back-dated event with earlier `occurred_at` must not clobber a
        // more-recently-occurring observation.
        let entry = state.by_symbol.entry(symbol);
        use std::collections::hash_map::Entry;
        match entry {
            Entry::Vacant(slot) => {
                slot.insert((env.occurred_at, return_));
            }
            Entry::Occupied(mut slot) => {
                let (existing_at, _) = *slot.get();
                if env.occurred_at >= existing_at {
                    slot.insert((env.occurred_at, return_));
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::codec;
    use domain::id::EventId;
    use domain::rate::ReturnRate;
    use test_support::ts;

    use events::{Actor, EventLog, SamplerId, SystemActor, project};
    use rust_decimal::Decimal;

    fn actor() -> Actor {
        Actor::System(SystemActor::Sampler(SamplerId("test".into())))
    }

    fn returns_envelope(symbol: &str, at: Timestamp, rate: Decimal) -> EventEnvelope {
        let payload = MarketEvent::ReturnsObserved {
            symbol: Symbol::new(symbol),
            return_: ReturnRate::new(rate),
        };
        codec::encode(&payload, EventId::new(), at, at, actor())
    }

    #[test]
    fn empty_log_yields_empty_projection() {
        let log = EventLog::in_memory();
        let state = project(&log, &MarketProjector, None).unwrap();
        assert_eq!(state.symbol_count(), 0);
        assert!(state.latest(&Symbol::new("X")).is_none());
    }

    #[test]
    fn single_event_records_latest_for_symbol() {
        let mut log = EventLog::in_memory();
        let r = Decimal::new(123, 4); // 0.0123
        log.append(returns_envelope("S", ts(2026, 1), r)).unwrap();

        let state = project(&log, &MarketProjector, None).unwrap();
        assert_eq!(state.symbol_count(), 1);
        assert_eq!(state.latest(&Symbol::new("S")), Some(ReturnRate::new(r)));
        assert_eq!(state.latest_at(&Symbol::new("S")), Some(ts(2026, 1)));
    }

    #[test]
    fn later_observation_overwrites_earlier() {
        let mut log = EventLog::in_memory();
        log.append(returns_envelope("S", ts(2026, 1), Decimal::new(100, 4)))
            .unwrap();
        log.append(returns_envelope("S", ts(2026, 2), Decimal::new(200, 4)))
            .unwrap();

        let state = project(&log, &MarketProjector, None).unwrap();
        assert_eq!(
            state.latest(&Symbol::new("S")),
            Some(ReturnRate::new(Decimal::new(200, 4))),
            "the later observation wins"
        );
    }

    #[test]
    fn back_dated_event_does_not_overwrite_more_recent_observation() {
        // Append a 2026-02 observation, then a back-dated 2026-01 one.
        // The 2026-02 value should remain the "latest".
        let mut log = EventLog::in_memory();
        log.append(returns_envelope("S", ts(2026, 2), Decimal::new(200, 4)))
            .unwrap();
        log.append(returns_envelope("S", ts(2026, 1), Decimal::new(100, 4)))
            .unwrap();

        let state = project(&log, &MarketProjector, None).unwrap();
        assert_eq!(
            state.latest(&Symbol::new("S")),
            Some(ReturnRate::new(Decimal::new(200, 4))),
            "back-dated event must not clobber more-recent observation"
        );
        assert_eq!(state.latest_at(&Symbol::new("S")), Some(ts(2026, 2)));
    }

    #[test]
    fn distinct_symbols_tracked_independently() {
        let mut log = EventLog::in_memory();
        log.append(returns_envelope("S", ts(2026, 1), Decimal::new(100, 4)))
            .unwrap();
        log.append(returns_envelope("B", ts(2026, 1), Decimal::new(50, 4)))
            .unwrap();

        let state = project(&log, &MarketProjector, None).unwrap();
        assert_eq!(state.symbol_count(), 2);
        assert_eq!(
            state.latest(&Symbol::new("S")),
            Some(ReturnRate::new(Decimal::new(100, 4)))
        );
        assert_eq!(
            state.latest(&Symbol::new("B")),
            Some(ReturnRate::new(Decimal::new(50, 4)))
        );
    }

    #[test]
    fn non_market_envelopes_are_ignored() {
        // An envelope whose variant doesn't start with "MarketEvent::" must
        // not crash or affect the projection.
        let mut log = EventLog::in_memory();
        let t = ts(2026, 1);
        log.append(EventEnvelope {
            id: EventId::new(),
            occurred_at: t,
            recorded_at: t,
            actor: actor(),
            variant: "Other::Whatever".into(),
            schema_version: 1,
            payload: vec![],
        })
        .unwrap();
        log.append(returns_envelope("S", t, Decimal::new(100, 4)))
            .unwrap();

        let state = project(&log, &MarketProjector, None).unwrap();
        assert_eq!(state.symbol_count(), 1);
    }

    #[test]
    fn project_with_until_respects_cutoff() {
        let mut log = EventLog::in_memory();
        log.append(returns_envelope("S", ts(2026, 1), Decimal::new(100, 4)))
            .unwrap();
        log.append(returns_envelope("S", ts(2026, 2), Decimal::new(200, 4)))
            .unwrap();
        log.append(returns_envelope("S", ts(2026, 3), Decimal::new(300, 4)))
            .unwrap();

        let state = project(&log, &MarketProjector, Some(ts(2026, 2))).unwrap();
        assert_eq!(
            state.latest(&Symbol::new("S")),
            Some(ReturnRate::new(Decimal::new(200, 4))),
            "events after the cutoff must not be applied"
        );
    }
}
