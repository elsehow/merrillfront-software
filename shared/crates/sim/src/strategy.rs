//! `Strategy` — per-turn typed-decision emitter; structural peer of `Sampler`.
//!
//! Per ADRs 0002, 0003, and 0004: `init_path(view, seed)` builds per-path
//! precomputed state once; `act(view, &state, t, seed)` emits
//! `Vec<Action>` per turn. The `MCRunner` materializes each emitted
//! Action into an envelope-wrapped event tagged with
//! `Actor::System(Strategy(strategy.id()))` and appends to the path log.
//!
//! Symmetric with `Sampler` modulo the return type (Sampler emits world
//! facts; Strategy emits typed decisions). State on Strategy is `&` (not
//! `&mut`) because strategy precomputes are "computed once, read many
//! times" for the path's duration; the type system enforces immutability.
//!
//! **Trait location.** This file is in `crates/sim/` rather than
//! `crates/strategy/` to avoid a circular dep with `MCRunner`. Concrete
//! strategy families (TpawStrategy, GuyttonKlinger, StaticStrategy)
//! arrive in `crates/strategy/` in Phase 1d.5+.

use crate::action::{Action, ActionKind};
use crate::portfolio_state::PortfolioState;
use crate::strategy_view::StrategyView;
use domain::time::Timestamp;
use events::StrategyId;

/// Per-turn typed-decision emitter.
///
/// Implementations must be **deterministic in `(prior log, state, t, seed)`**
/// at `act`. Stateless strategies use `type PathState = ();`.
pub trait Strategy {
    /// Optional conditional source forecasts, compiled once and shared across
    /// paths. Accounting middleware observes these without changing actual cash.
    fn forecast_sources(&self) -> Option<std::sync::Arc<crate::forecast_source::ForecastSources>> {
        None
    }

    fn funding_policy(&self) -> crate::portfolio_state::funding::FundingPolicy {
        Default::default()
    }

    /// Per-path scratch and precomputed state (e.g., TpawStrategy's MFN
    /// tables). Built once in `init_path`; immutable for the path's
    /// duration.
    type PathState: Send;

    /// Stable identifier; stamped into `Actor::System(Strategy(...))` for
    /// every materialized Action this strategy emits.
    fn id(&self) -> StrategyId;

    /// Construct the per-path state once at the start of each path.
    /// Receives a `SimView` over the prior log and the path seed.
    fn init_path<V: StrategyView>(&self, view: &V, seed: u64) -> Self::PathState;

    /// Emit typed decisions for turn `t`. Reads state through `view`
    /// (earlier turns and this month's opening levels, before this
    /// month's draws) and the precomputed `state`. Per-turn
    /// seed is available for strategies that want randomization (rare;
    /// most strategies are deterministic given inputs).
    fn act<V: StrategyView>(
        &self,
        view: &V,
        state: &Self::PathState,
        t: Timestamp,
        seed: u64,
    ) -> Vec<Action>;

    /// What the household's contracts bring at the month's own events, once
    /// the step has drawn them: a life policy's proceeds at the insured's
    /// death, a disability benefit starting or stopping with a disability,
    /// a housing hedge following a forced move's rent. The runner asks after
    /// the month is decided (`act`) and its draws are folded, and carries
    /// the actions out with the month's. They are never decisions: the
    /// runner admits only [`ActionKind::is_brought_by_events`] kinds, so no
    /// trade, allocation or spending can be chosen from what the month
    /// brought. Default: nothing.
    fn events_bring<V: StrategyView>(
        &self,
        _view: &V,
        _state: &Self::PathState,
        _t: Timestamp,
        _seed: u64,
    ) -> Vec<Action> {
        Vec::new()
    }

    /// Declare which `ActionKind`s this strategy may emit. Used by
    /// `WithOverlay::new` (crates/strategy) for compose-time conflict
    /// detection and `emits()`-union bookkeeping. Default returns `&[]`
    /// (emits nothing); override to be explicit.
    fn emits(&self) -> &[ActionKind] {
        &[]
    }

    /// Step the portfolio live state forward after this turn's emissions.
    /// Called by `MCRunner` once per turn after `act` and after action
    /// materialization. The strategy reads `view.market()` (for returns
    /// just sampled), its own `PathState` (for income/expenses by MFN),
    /// and the `actions` it just emitted; returns the new portfolio
    /// state.
    ///
    /// Default: return `prior` unchanged. Strategies that move wealth
    /// override (`TpawStrategy`, future `StaticStrategy`, etc.).
    ///
    /// **Single-strategy contract.** Phase 1d.6 assumes one strategy per
    /// runner. CoherentStrategy composition (Phase 6) will reformulate
    /// this as a composer-level fold.
    fn fold_portfolio<V: StrategyView>(
        &self,
        prior: PortfolioState,
        _state: &Self::PathState,
        _actions: &[Action],
        _view: &V,
        _t: Timestamp,
    ) -> PortfolioState {
        prior
    }
}

/// Runner-injected **builder seams** (ADR 0111) — the construction-time
/// injections the scoring CLI applies to the TOP-LEVEL strategy, split off the
/// per-turn [`Strategy`] contract:
///
/// - [`with_expected_investment_tax`](Self::with_expected_investment_tax) /
///   [`uses_tax_aware_anchor`](Self::uses_tax_aware_anchor) — the expected
///   investment-tax series netting the expected-wealth anchor (ADR 0080).
/// - [`with_spending_planning_horizon`](Self::with_spending_planning_horizon)
///   — the realistic spending-planning horizon (ADR 0081 Decision 1).
/// - [`with_flex_priority`](Self::with_flex_priority) — the senior-first
///   priority-tranche flexible demand schedule (ADR 0091).
///
/// **Leaf strategies opt in explicitly**: a seam-consuming base overrides the
/// methods (`TpawStrategy`); a seam-less base writes an empty impl, making the
/// no-op visible. **Decorators must NOT implement this trait directly** —
/// they implement [`DecoratesStrategy`] and inherit the forwarding from the
/// blanket impl below, so an injection can never be silently dropped by a
/// wrapper (the tk tzfe3v footgun). Trait coherence enforces the split: a
/// type cannot have both a direct impl and the blanket one.
pub trait StrategySeams: Sized {
    /// Inject a per-month expected investment-tax series (USD) that nets the
    /// strategy's expected-wealth anchor, so its spending-scale dial compares
    /// realized *post-tax* wealth against a *post-tax* expectation (ADR 0080).
    /// The slice length is `horizon_months`. Default: no-op — a strategy with
    /// no tax-aware anchor (and any frictionless run, which never sets it)
    /// ignores the series and stays byte-identical. `TpawStrategy` overrides.
    fn with_expected_investment_tax(self, _by_mfn: Vec<f64>) -> Self {
        self
    }

    /// Whether this strategy consumes an expected-investment-tax series (ADR
    /// 0080). Lets the runner skip the preliminary estimation MC for strategies
    /// that would ignore it. Default `false`; `TpawStrategy` overrides.
    fn uses_tax_aware_anchor(&self) -> bool {
        false
    }

    /// Amortize the strategy's discretionary spend-down over `months` (the
    /// household's realistic spending horizon = expected lifespan) instead of
    /// the full simulation horizon (ADR 0081 Decision 1). Decoupled from the
    /// sim's forced-death horizon, which still bounds path truncation and the
    /// income/essential liability NPVs. Default: no-op — a strategy with no
    /// separate spending horizon ignores it and stays byte-identical.
    /// `TpawStrategy` overrides.
    fn with_spending_planning_horizon(self, _months: usize) -> Self {
        self
    }

    /// Supply the flexible demand schedule split into **priority tranches**
    /// (senior-first), so the flexible *withdrawal* can be priority-aware: a
    /// senior goal's funding is not reduced by deleting a junior one (ADR 0091
    /// goal-set monotonicity). `demand_by_priority[p][m]` is goal-of-rank-`p`'s
    /// flexible demand at month `m` over the full horizon, with a final
    /// catch-all tranche for flexible flows bound to no goal (so the tranches
    /// sum to the aggregate flexible schedule). Default: no-op — a goal-blind
    /// strategy ignores it and stays byte-identical. `TpawStrategy` overrides.
    fn with_flex_priority(self, _demand_by_priority: Vec<Vec<f64>>) -> Self {
        self
    }
}

/// A strategy **decorator**: wraps exactly one inner wealth-owning base
/// strategy and stays transparent to the runner-injected builder seams
/// ([`StrategySeams`]) via the blanket impl below. Implemented by the two
/// composition shapes in `crates/strategy` (`WithOverlay` and the
/// `impl_strategy_newtype!` newtype wrappers); the forwarding is written ONCE
/// here rather than hand-copied per combinator (ADR 0111).
pub trait DecoratesStrategy {
    /// The wrapped base strategy (the fold owner, which the seams belong to).
    type Base: Strategy;
    /// Borrow the base.
    fn base(&self) -> &Self::Base;
    /// Rebuild `self` around a transformed base. Seam injections alter neither
    /// the decorator's cached id nor its `emits()` set, so replacing the base
    /// in place is sound.
    fn map_base(self, f: impl FnOnce(Self::Base) -> Self::Base) -> Self;
}

/// The single seam-forwarding implementation for every decorator (ADR 0111):
/// each [`StrategySeams`] method is delegated to the wrapped base, so the
/// injections the runner applies to the top-level strategy reach the innermost
/// seam-consuming base through any decorator stack.
impl<T: DecoratesStrategy> StrategySeams for T
where
    T::Base: StrategySeams,
{
    fn with_expected_investment_tax(self, by_mfn: Vec<f64>) -> Self {
        self.map_base(|b| b.with_expected_investment_tax(by_mfn))
    }

    fn uses_tax_aware_anchor(&self) -> bool {
        self.base().uses_tax_aware_anchor()
    }

    fn with_spending_planning_horizon(self, months: usize) -> Self {
        self.map_base(|b| b.with_spending_planning_horizon(months))
    }

    fn with_flex_priority(self, demand_by_priority: Vec<Vec<f64>>) -> Self {
        self.map_base(|b| b.with_flex_priority(demand_by_priority))
    }
}

/// The "no strategy" placeholder. Emits nothing; declares no
/// `ActionKind`s. Used for `MCRunner<C, NoStrategy>` configurations that
/// run samplers only (e.g., Phase 1d.3 tests, market-data scraping).
///
/// `MCRunner::new(chain, turns)` constructs `MCRunner<C, NoStrategy>` via
/// a constructor reserved for this type — existing single-sampler call
/// sites continue to compile without modification.
#[derive(Debug, Clone, Copy)]
pub struct NoStrategy;

impl Strategy for NoStrategy {
    type PathState = ();

    fn id(&self) -> StrategyId {
        StrategyId("no-strategy".into())
    }

    fn init_path<V: StrategyView>(&self, _view: &V, _seed: u64) -> Self::PathState {}

    fn act<V: StrategyView>(
        &self,
        _view: &V,
        _state: &Self::PathState,
        _t: Timestamp,
        _seed: u64,
    ) -> Vec<Action> {
        Vec::new()
    }
}

/// `NoStrategy` consumes no builder seam — explicit no-op opt-in (ADR 0111).
impl StrategySeams for NoStrategy {}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::view::SimView;
    use events::EventLog;

    // NoStrategy::PathState is `()` — clippy flags the unit binding,
    // but we keep the structurally-correct init_path → act shape that
    // real callers use.
    #[allow(clippy::let_unit_value)]
    #[test]
    fn no_strategy_emits_no_actions() {
        let s = NoStrategy;
        let log = EventLog::in_memory();
        let portfolio = PortfolioState::default();
        let market = market::MarketState::empty();
        let cashflow = cashflow::CashflowState::empty();
        let preference = preference::PreferenceSnapshot::default();
        let household = crate::household_state::HouseholdSnapshot::empty();
        let tax = crate::tax_state::TaxState::default();
        let horizon = domain::time::TimeRange::new(domain::time::Timestamp::now(), 0);
        let view = SimView::new(
            &log,
            &portfolio,
            &market,
            &cashflow,
            &preference,
            &household,
            &tax,
            &horizon,
        );
        let state = s.init_path(&view, 42);
        let t = Timestamp::from_date(domain::time::Date::from_ymd(2026, 1, 1).unwrap());
        let actions = s.act(&view, &state, t, 42);
        assert!(actions.is_empty());
    }

    #[test]
    fn no_strategy_emits_nothing_declared() {
        let s = NoStrategy;
        assert_eq!(s.emits(), &[] as &[ActionKind]);
    }

    #[test]
    fn no_strategy_id_is_stable() {
        let a = NoStrategy.id();
        let b = NoStrategy.id();
        assert_eq!(a, b);
    }

    #[allow(clippy::let_unit_value)]
    #[test]
    fn no_strategy_fold_portfolio_is_identity() {
        let s = NoStrategy;
        let log = EventLog::in_memory();
        let portfolio = PortfolioState::default();
        let market = market::MarketState::empty();
        let cashflow = cashflow::CashflowState::empty();
        let preference = preference::PreferenceSnapshot::default();
        let household = crate::household_state::HouseholdSnapshot::empty();
        let tax = crate::tax_state::TaxState::default();
        let horizon = domain::time::TimeRange::new(domain::time::Timestamp::now(), 0);
        let view = SimView::new(
            &log,
            &portfolio,
            &market,
            &cashflow,
            &preference,
            &household,
            &tax,
            &horizon,
        );
        let state = s.init_path(&view, 42);
        let t = Timestamp::from_date(domain::time::Date::from_ymd(2026, 1, 1).unwrap());
        let prior = PortfolioState::new(100_000.0, 0.6);
        let next = s.fold_portfolio(prior.clone(), &state, &[], &view, t);
        assert_eq!(next, prior);
    }
}
