//! `MockSampler` — test-fixture `Sampler` impl.
//!
//! Holds a `Vec<EventEnvelope>` at construction; on each `sample(prior, _,
//! t, seed)` call, returns the held events whose `occurred_at == t`. The
//! caller pre-tags each event with the turn it belongs to. Ignores
//! `prior`, `state`, and `seed` — those parameters exist for real-sampler
//! impls.
//!
//! **Pass-through, not stamping.** The caller controls every field on every
//! event (including `actor`). Real samplers (`BlockBootstrapSampler` Phase 1c,
//! regime + hazard marginals Phase 5) stamp their own
//! `Actor::System(SystemActor::Sampler(...))` on emitted events; MockSampler
//! does not, on purpose, so callers can construct whatever-shaped paths they
//! need.

use crate::sampler::Sampler;
use crate::view::SimView;
use domain::time::Timestamp;
use events::EventEnvelope;

/// A `Sampler` that emits a pre-scripted set of events at each turn.
///
/// Construct with [`MockSampler::new`]; on each `sample(_, _, t, _)` call,
/// returns clones of the held events whose `occurred_at == t`, in their
/// original declaration order. Events whose `occurred_at` doesn't match any
/// turn the runner iterates over are silently dropped — pre-tag carefully
/// in tests.
#[derive(Debug, Clone)]
pub struct MockSampler {
    events: Vec<EventEnvelope>,
    opening: Vec<EventEnvelope>,
}

impl MockSampler {
    pub fn new(events: Vec<EventEnvelope>) -> Self {
        Self {
            events,
            opening: Vec::new(),
        }
    }

    /// A sampler that emits `events` as the production chain does: each turn
    /// opens with those known when its month opens ([`known_at_opening`]) and
    /// draws the rest after the month is decided.
    pub fn by_phase(events: Vec<EventEnvelope>) -> Self {
        let (opening, events) = events.into_iter().partition(known_at_opening);
        Self { events, opening }
    }

    /// The same sampler, opening each turn with `opening`'s envelopes whose
    /// `occurred_at == t` (what is known before the month is decided, such as
    /// the level its exchange rate opens at); `new`'s are the month's draws.
    pub fn with_opening(mut self, opening: Vec<EventEnvelope>) -> Self {
        self.opening = opening;
        self
    }
}

/// Whether `env` is known when its month opens, before the month is
/// decided: a level the month's market opens at
/// ([`crate::block_bootstrap::OPENING_LEVELS`]). Everything else, every
/// other market observation and every household event (an income event, a
/// death), is one of the month's draws. The runners refuse a month that
/// opens with anything else.
pub fn known_at_opening(env: &EventEnvelope) -> bool {
    env.variant.starts_with("MarketEvent::")
        && matches!(market::codec::decode(env),
            Ok(market::MarketEvent::ReturnsObserved { symbol, .. })
                if crate::block_bootstrap::OPENING_LEVELS.contains(&symbol.as_str()))
}

impl Sampler for MockSampler {
    type PathState = ();

    fn init_path(&self, _view: &SimView, _seed: u64) -> Self::PathState {}

    fn sample(
        &self,
        _view: &SimView,
        _state: &mut Self::PathState,
        t: Timestamp,
        _seed: u64,
        _event_id_counter: &mut u64,
    ) -> Vec<EventEnvelope> {
        // MockSampler passes through caller-constructed envelopes verbatim
        // (including their pre-stamped EventIds), so the counter is unused.
        self.events
            .iter()
            .filter(|e| e.occurred_at == t)
            .cloned()
            .collect()
    }

    fn opening(
        &self,
        _view: &SimView,
        _state: &mut Self::PathState,
        t: Timestamp,
        _seed: u64,
        _event_id_counter: &mut u64,
    ) -> Vec<EventEnvelope> {
        self.opening
            .iter()
            .filter(|e| e.occurred_at == t)
            .cloned()
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::id::EventId;
    use domain::time::Date;
    use events::{Actor, EventLog, SamplerId, SystemActor};

    fn env_at(date: (i32, u32, u32)) -> EventEnvelope {
        let t = Timestamp::from_date(Date::from_ymd(date.0, date.1, date.2).unwrap());
        EventEnvelope {
            id: EventId::new(),
            occurred_at: t,
            recorded_at: t,
            actor: Actor::System(SystemActor::Sampler(SamplerId("mock".into()))),
            variant: "Test::Tick".into(),
            schema_version: 1,
            payload: vec![],
        }
    }

    fn ts(date: (i32, u32, u32)) -> Timestamp {
        Timestamp::from_date(Date::from_ymd(date.0, date.1, date.2).unwrap())
    }

    // MockSampler::PathState is `()` — clippy flags the unit binding, but
    // we keep the structurally-correct init_path → sample shape that real
    // callers use.
    #[allow(clippy::let_unit_value)]
    fn run_sample(
        sampler: &MockSampler,
        log: &EventLog,
        t: Timestamp,
        seed: u64,
    ) -> Vec<EventEnvelope> {
        let portfolio = crate::portfolio_state::PortfolioState::default();
        let market = market::MarketState::empty();
        let cashflow = cashflow::CashflowState::empty();
        let preference = preference::PreferenceSnapshot::default();
        let household = crate::household_state::HouseholdSnapshot::empty();
        let tax = crate::tax_state::TaxState::default();
        let horizon = domain::time::TimeRange::new(domain::time::Timestamp::now(), 0);
        let view = SimView::new(
            log,
            &portfolio,
            &market,
            &cashflow,
            &preference,
            &household,
            &tax,
            &horizon,
        );
        let mut state = sampler.init_path(&view, seed);
        let mut counter = 0u64;
        sampler.sample(&view, &mut state, t, seed, &mut counter)
    }

    #[test]
    fn empty_sampler_emits_nothing() {
        let sampler = MockSampler::new(vec![]);
        let log = EventLog::in_memory();
        let emitted = run_sample(&sampler, &log, ts((2026, 1, 1)), 0);
        assert!(emitted.is_empty());
    }

    #[test]
    fn emits_only_events_matching_turn() {
        let e1 = env_at((2026, 1, 1));
        let e2 = env_at((2026, 2, 1));
        let e3 = env_at((2026, 3, 1));
        let ids = [e1.id, e2.id, e3.id];
        let sampler = MockSampler::new(vec![e1, e2, e3]);
        let log = EventLog::in_memory();

        let jan = run_sample(&sampler, &log, ts((2026, 1, 1)), 0);
        assert_eq!(jan.len(), 1);
        assert_eq!(jan[0].id, ids[0]);

        let feb = run_sample(&sampler, &log, ts((2026, 2, 1)), 0);
        assert_eq!(feb.len(), 1);
        assert_eq!(feb[0].id, ids[1]);

        let dec = run_sample(&sampler, &log, ts((2026, 12, 1)), 0);
        assert!(dec.is_empty(), "no events tagged at December");
    }

    #[test]
    fn preserves_declaration_order_within_a_turn() {
        let e1 = env_at((2026, 1, 1));
        let e2 = env_at((2026, 1, 1));
        let e3 = env_at((2026, 1, 1));
        let ids = [e1.id, e2.id, e3.id];
        let sampler = MockSampler::new(vec![e1, e2, e3]);
        let log = EventLog::in_memory();

        let emitted = run_sample(&sampler, &log, ts((2026, 1, 1)), 0);
        let got: Vec<_> = emitted.iter().map(|e| e.id).collect();
        assert_eq!(got, ids);
    }

    #[test]
    fn sample_is_seed_independent() {
        let sampler = MockSampler::new(vec![env_at((2026, 1, 1))]);
        let log = EventLog::in_memory();
        let a = run_sample(&sampler, &log, ts((2026, 1, 1)), 1);
        let b = run_sample(&sampler, &log, ts((2026, 1, 1)), 999_999);
        let a_ids: Vec<_> = a.iter().map(|e| e.id).collect();
        let b_ids: Vec<_> = b.iter().map(|e| e.id).collect();
        assert_eq!(a_ids, b_ids);
    }
}
