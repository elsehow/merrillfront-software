//! `SamplerChain` — composition trait for one-or-more samplers per turn.
//!
//! Per [ADR 0005](../../../docs/architecture/decisions/0005-compile-time-composition.md),
//! sampler composition is compile-time-typed. `SamplerChain::fire` is a
//! pure function from `(view, state, t, seed)` to `Vec<EventEnvelope>`;
//! the runner appends those events and folds them into live state. This
//! shape (refined in Phase 3 task 11) lets chains/component samplers
//! read the runner's live `PortfolioState` / `HouseholdSnapshot` /
//! `MarketState` / horizon — necessary for mortality's
//! `wealth_at_death`, scoring's withdrawal sweep, and future hazard
//! samplers that condition on portfolio state.
//!
//! Two ways to get a `SamplerChain` impl:
//! - **Single sampler:** any `S: Sampler` is automatically a one-element
//!   chain via the blanket impl below. Callers using a single sampler pass
//!   it directly to `MCRunner::new` and the blanket impl handles
//!   `init_path` / `fire`.
//! - **Multiple samplers:** define a named struct whose fields are the
//!   component samplers and hand-write `SamplerChain`. Each chain declares
//!   its own per-sub-sampler seed-tag scheme. Phase 3 ships
//!   `JointMCSamplerChain { market, mortality }`; future chains
//!   (regime → returns → hazards) follow the same pattern.

use crate::sampler::Sampler;
use crate::view::SimView;
use domain::time::Timestamp;
use events::EventEnvelope;

/// One-or-more samplers fired in declared order per turn.
///
/// `init_path` runs once per path; `fire` runs once per turn and must
/// advance the log to include this turn's stochastic emissions.
/// Implementations must be **deterministic in `(prior log, state, t, seed)`**.
///
/// **Discipline:** chains must only append *stochastic* events emitted by
/// their component samplers. Reordering, removing, or mutating prior
/// envelopes is forbidden. The `EventLog` API is append-only by
/// construction (no `remove` / `replace`), so the worst a misbehaving
/// chain can do is append things it shouldn't — caught by test review.
pub trait SamplerChain {
    /// Per-path scratch and precomputed state, typically a struct
    /// composing each component sampler's `PathState`.
    type PathState: Send;

    /// Construct the per-path state once at the start of each path.
    /// Receives a `SimView` over the prior log and the path seed.
    fn init_path(&self, view: &SimView, seed: u64) -> Self::PathState;

    /// Emit stochastic events for turn `t` against `view`. The runner
    /// appends the returned events to its log and folds them into live
    /// states. Implementations must be deterministic in
    /// `(view, state, t, seed)`.
    ///
    /// `event_id_counter` is the runner's per-path EventId counter,
    /// threaded through to component samplers — see `Sampler::sample`.
    fn fire(
        &self,
        view: &SimView,
        state: &mut Self::PathState,
        t: Timestamp,
        seed: u64,
        event_id_counter: &mut u64,
    ) -> Vec<EventEnvelope>;

    /// Emit what is known when month `t` opens, before its draws
    /// ([`crate::Sampler::opening`]). The runner folds these, lets the
    /// strategy decide, and only then calls [`Self::fire`]. The default
    /// emits nothing.
    fn opening(
        &self,
        _view: &SimView,
        _state: &mut Self::PathState,
        _t: Timestamp,
        _seed: u64,
        _event_id_counter: &mut u64,
    ) -> Vec<EventEnvelope> {
        Vec::new()
    }
}

/// Blanket impl: any solitary `Sampler` is a one-element `SamplerChain`.
/// Delegates both methods straight to the underlying `Sampler` trait.
impl<S: Sampler> SamplerChain for S {
    type PathState = <S as Sampler>::PathState;

    fn init_path(&self, view: &SimView, seed: u64) -> Self::PathState {
        Sampler::init_path(self, view, seed)
    }

    fn fire(
        &self,
        view: &SimView,
        state: &mut Self::PathState,
        t: Timestamp,
        seed: u64,
        event_id_counter: &mut u64,
    ) -> Vec<EventEnvelope> {
        Sampler::sample(self, view, state, t, seed, event_id_counter)
    }

    fn opening(
        &self,
        view: &SimView,
        state: &mut Self::PathState,
        t: Timestamp,
        seed: u64,
        event_id_counter: &mut u64,
    ) -> Vec<EventEnvelope> {
        Sampler::opening(self, view, state, t, seed, event_id_counter)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::household_state::HouseholdSnapshot;
    use crate::mock::MockSampler;
    use crate::portfolio_state::PortfolioState;
    use crate::sampler::Sampler;
    use crate::tax_state::TaxState;
    use cashflow::CashflowState;
    use domain::id::EventId;
    use domain::time::{Date, TimeRange};
    use events::{Actor, EventEnvelope, EventLog, SamplerId, SystemActor};
    use market::MarketState;
    use preference::PreferenceSnapshot;

    fn ts(date: (i32, u32, u32)) -> Timestamp {
        Timestamp::from_date(Date::from_ymd(date.0, date.1, date.2).unwrap())
    }

    fn env(at: Timestamp, tag: &str) -> EventEnvelope {
        EventEnvelope {
            id: EventId::new(),
            occurred_at: at,
            recorded_at: at,
            actor: Actor::System(SystemActor::Sampler(SamplerId(tag.into()))),
            variant: format!("Test::{tag}"),
            schema_version: 1,
            payload: vec![],
        }
    }

    /// Test-only owner of default-empty live states. Hold on the
    /// stack alongside an `EventLog`; pass refs into `SimView::new`
    /// via `view(log)`. Convenience for sampler-chain tests that
    /// don't care about live-state values.
    struct Empties {
        portfolio: PortfolioState,
        market: MarketState,
        cashflow: CashflowState,
        preference: PreferenceSnapshot,
        household: HouseholdSnapshot,
        tax: TaxState,
        horizon: TimeRange,
    }

    impl Empties {
        fn new() -> Self {
            Self {
                portfolio: PortfolioState::default(),
                market: MarketState::empty(),
                cashflow: CashflowState::empty(),
                preference: PreferenceSnapshot::default(),
                household: HouseholdSnapshot::empty(),
                tax: TaxState::default(),
                horizon: TimeRange::new(Timestamp::now(), 0),
            }
        }

        fn view<'a>(&'a self, log: &'a EventLog) -> SimView<'a> {
            SimView::new(
                log,
                &self.portfolio,
                &self.market,
                &self.cashflow,
                &self.preference,
                &self.household,
                &self.tax,
                &self.horizon,
            )
        }
    }

    // MockSampler::PathState is `()` — clippy flags the unit binding, but
    // we keep the structurally-correct init_path → fire shape that real
    // callers use.
    #[allow(clippy::let_unit_value)]
    #[test]
    fn blanket_impl_fire_returns_events_from_underlying_sampler() {
        let t = ts((2026, 1, 1));
        let sampler = MockSampler::new(vec![env(t, "x")]);
        let log = EventLog::in_memory();
        let e = Empties::new();
        let view = e.view(&log);

        let mut state = <MockSampler as SamplerChain>::init_path(&sampler, &view, 0);
        let mut counter = 0u64;
        let events =
            <MockSampler as SamplerChain>::fire(&sampler, &view, &mut state, t, 0, &mut counter);

        assert_eq!(events.len(), 1);
        assert_eq!(events[0].variant, "Test::x");
    }

    #[allow(clippy::let_unit_value)]
    #[test]
    fn blanket_impl_init_path_delegates_to_sampler() {
        let sampler = MockSampler::new(vec![]);
        let log = EventLog::in_memory();
        let e = Empties::new();
        let view = e.view(&log);
        let _state: <MockSampler as SamplerChain>::PathState =
            <MockSampler as SamplerChain>::init_path(&sampler, &view, 0);
    }

    #[allow(clippy::let_unit_value)]
    #[test]
    fn blanket_impl_fire_with_empty_emissions_returns_empty_vec() {
        let sampler = MockSampler::new(vec![]);
        let log = EventLog::in_memory();
        let e = Empties::new();
        let view = e.view(&log);

        let mut state = <MockSampler as SamplerChain>::init_path(&sampler, &view, 0);
        let mut counter = 0u64;
        let events = <MockSampler as SamplerChain>::fire(
            &sampler,
            &view,
            &mut state,
            ts((2026, 1, 1)),
            0,
            &mut counter,
        );

        assert!(events.is_empty());
    }

    /// Test-only named chain — composes two `Sampler` impls into a
    /// single `SamplerChain`. Concatenates emissions in declared
    /// order; both sub-samplers see the same input view. Within-turn
    /// cascading (B reading A's emissions) is intentionally NOT
    /// supported by the per-fire API — chains that need cascading
    /// must orchestrate it internally (clone log, append A's events,
    /// build a fresh view for B). Phase 3 JointMCSamplerChain doesn't
    /// need cascading; mortality reads `view.portfolio()`, not
    /// market-event emissions.
    pub(super) struct TwoSamplers<A: Sampler, B: Sampler> {
        pub a: A,
        pub b: B,
    }

    pub(super) struct TwoSamplerState<A: Sampler, B: Sampler> {
        pub a: A::PathState,
        pub b: B::PathState,
    }

    impl<A, B> SamplerChain for TwoSamplers<A, B>
    where
        A: Sampler,
        B: Sampler,
        A::PathState: Send,
        B::PathState: Send,
    {
        type PathState = TwoSamplerState<A, B>;

        fn init_path(&self, view: &SimView, seed: u64) -> Self::PathState {
            TwoSamplerState {
                a: self.a.init_path(view, seed),
                b: self.b.init_path(view, seed),
            }
        }

        fn fire(
            &self,
            view: &SimView,
            state: &mut Self::PathState,
            t: Timestamp,
            seed: u64,
            event_id_counter: &mut u64,
        ) -> Vec<EventEnvelope> {
            let mut out = self.a.sample(view, &mut state.a, t, seed, event_id_counter);
            out.extend(self.b.sample(view, &mut state.b, t, seed, event_id_counter));
            out
        }
    }

    #[test]
    fn two_samplers_chain_concatenates_in_declared_order() {
        // a emits "a"; b emits "b". chain.fire returns [a, b].
        let t = ts((2026, 1, 1));
        let a = MockSampler::new(vec![env(t, "a")]);
        let b = MockSampler::new(vec![env(t, "b")]);
        let chain = TwoSamplers { a, b };
        let log = EventLog::in_memory();
        let e = Empties::new();
        let view = e.view(&log);

        let mut state = chain.init_path(&view, 0);
        let mut counter = 0u64;
        let events = chain.fire(&view, &mut state, t, 0, &mut counter);
        let variants: Vec<_> = events.iter().map(|e| e.variant.clone()).collect();
        assert_eq!(variants, vec!["Test::a".to_string(), "Test::b".to_string()]);
    }
}
