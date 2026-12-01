//! `MarketState` — runner-maintained live state for market observations.
//!
//! Per Phase 2a design D6: replaces the lazy `OnceCell<MarketProjection>`
//! formerly held by `SimView`. The runner walks the prior log once at
//! `init_path` (via `from_log`) and folds sampler-emitted envelopes per
//! turn (via `fold`), so every `MarketView::latest()` read is O(1)
//! instead of an O(events) re-projection — eliminating the quadratic
//! identified in `docs/architecture/notes/2026-05-12-test-perf-marketview-quadratic.md`.

use crate::projection::{MarketProjection, MarketProjector};
use events::{EventEnvelope, EventLog, Projection};

pub struct MarketState {
    /// Projected state. Same `MarketProjection` type the lazy view used,
    /// kept live instead of re-projected.
    pub projection: MarketProjection,
}

impl MarketState {
    pub fn empty() -> Self {
        Self {
            projection: MarketProjection::default(),
        }
    }

    pub fn from_log(log: &EventLog) -> Self {
        let projection = events::project(log, &MarketProjector, None)
            .expect("MarketProjector::Error = Infallible; never fails");
        Self { projection }
    }

    /// Apply a single envelope. O(1) per call. Non-market envelopes are
    /// silently skipped (the projector handles the variant filter).
    /// Respects bi-temporal correctness: a back-dated envelope with
    /// earlier `occurred_at` will not clobber a more-recently-occurring
    /// observation — same semantics as `project(log)`.
    pub fn fold(&mut self, env: &EventEnvelope) {
        let _ = MarketProjector.apply(&mut self.projection, env);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::codec;
    use crate::events::MarketEvent;
    use domain::id::EventId;
    use domain::rate::ReturnRate;
    use domain::symbol::Symbol;
    use domain::time::Timestamp;
    use events::{Actor, EventLog, SamplerId, SystemActor};
    use rust_decimal::Decimal;
    use test_support::ts;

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
    fn empty_state_has_no_symbols() {
        let s = MarketState::empty();
        assert_eq!(s.projection.symbol_count(), 0);
        assert!(s.projection.latest(&Symbol::new("X")).is_none());
    }

    #[test]
    fn from_log_walks_all_observations() {
        let mut log = EventLog::in_memory();
        log.append(returns_envelope("S", ts(2026, 1), Decimal::new(100, 4)))
            .unwrap();
        log.append(returns_envelope("B", ts(2026, 1), Decimal::new(50, 4)))
            .unwrap();
        log.append(returns_envelope("S", ts(2026, 2), Decimal::new(200, 4)))
            .unwrap();

        let s = MarketState::from_log(&log);
        assert_eq!(s.projection.symbol_count(), 2);
        assert_eq!(
            s.projection.latest(&Symbol::new("S")),
            Some(ReturnRate::new(Decimal::new(200, 4))),
            "latest observation for S wins"
        );
        assert_eq!(
            s.projection.latest(&Symbol::new("B")),
            Some(ReturnRate::new(Decimal::new(50, 4)))
        );
    }

    #[test]
    fn fold_sequentially_matches_from_log() {
        let envs = vec![
            returns_envelope("S", ts(2026, 1), Decimal::new(100, 4)),
            returns_envelope("S", ts(2026, 2), Decimal::new(200, 4)),
            returns_envelope("B", ts(2026, 1), Decimal::new(50, 4)),
        ];
        let mut log = EventLog::in_memory();
        for env in &envs {
            log.append(env.clone()).unwrap();
        }
        let via_from_log = MarketState::from_log(&log);

        let mut via_fold = MarketState::empty();
        for env in &envs {
            via_fold.fold(env);
        }

        assert_eq!(
            via_from_log.projection.latest(&Symbol::new("S")),
            via_fold.projection.latest(&Symbol::new("S"))
        );
        assert_eq!(
            via_from_log.projection.latest(&Symbol::new("B")),
            via_fold.projection.latest(&Symbol::new("B"))
        );
        assert_eq!(
            via_from_log.projection.symbol_count(),
            via_fold.projection.symbol_count()
        );
    }

    #[test]
    fn fold_respects_bi_temporal_correctness() {
        // Fold a 2026-02 observation, then a back-dated 2026-01. The
        // 2026-02 value should remain "latest" — same semantics as the
        // `project(log)` path enforces.
        let mut s = MarketState::empty();
        s.fold(&returns_envelope("S", ts(2026, 2), Decimal::new(200, 4)));
        s.fold(&returns_envelope("S", ts(2026, 1), Decimal::new(100, 4)));

        assert_eq!(
            s.projection.latest(&Symbol::new("S")),
            Some(ReturnRate::new(Decimal::new(200, 4))),
            "back-dated envelope must not clobber more-recent observation"
        );
    }

    #[test]
    fn fold_ignores_non_market_envelopes() {
        let mut s = MarketState::empty();
        let t = ts(2026, 1);
        let foreign = EventEnvelope {
            id: EventId::new(),
            occurred_at: t,
            recorded_at: t,
            actor: actor(),
            variant: "OtherEvent::Whatever".into(),
            schema_version: 1,
            payload: vec![],
        };
        s.fold(&foreign);
        assert_eq!(s.projection.symbol_count(), 0);
    }
}
