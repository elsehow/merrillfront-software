//! `WithOverlay<Base, P>` — THE strategy combinator (ADR 0111): a base
//! strategy + zero-or-more stacked overlay components of one policy family
//! (ADR 0051; families: annuity ADR 0057, life ADR 0058, disability insurance
//! b4su/5h34, housing ADR 0074, flex-defense sleeve kptq3a).
//!
//! The single generic shape behind the per-family aliases
//! [`WithAnnuity`](crate::annuity::WithAnnuity),
//! [`WithLifeInsurance`](crate::life::WithLifeInsurance),
//! [`WithDisabilityInsurance`](crate::disability_insurance::WithDisabilityInsurance),
//! [`WithHousingPlan`](crate::housing::WithHousingPlan), and
//! [`WithFlexDefenseSleeve`](crate::flex_sleeve::WithFlexDefenseSleeve). The components are
//! carried as a `Vec` so the empty case is BYTE-IDENTICAL to the bare base:
//! `act` returns only the base's actions, no component path-state is read, and
//! `fold_portfolio` delegates verbatim. No component action is emitted, so
//! every runner overlay seam (L1 cashflow registration, L2 pre-fold trade, L3
//! post-fold debit/credit) stays a no-op and goldens don't move. A `Vec` of
//! exactly one policy is bit-identical to the old single-`Option` combinators
//! (components act independently and their actions are concatenated in order).
//!
//! Beyond `act`/`post_act`, a policy family may opt into the two seams a
//! fold-owning sleeve needs (ADR 0111 — formerly the hand-rolled
//! `WithFlexDefenseSleeve` `Strategy` impl):
//!
//! - [`OverlayPolicy::base_act_portfolio`] — act-time base-view masking (the
//!   cad-hedge i7ry pattern): the base sizes from a masked portfolio (e.g. its
//!   sleeve bucket detached) while components and `post_act` hooks read the
//!   original view.
//! - [`OverlayPolicy::pre_base_fold`] / [`OverlayPolicy::post_base_fold`] —
//!   fold wrapping around the base's SINGLE fold (ADR 0051 step 4): pre-hooks
//!   run in component order, then the base fold, then post-hooks in reverse
//!   (nesting) order, threading a per-turn [`OverlayPolicy::FoldMemo`].
//!
//! And [`OverlayPolicy::ID_TRANSPARENT`] for pure rewrite decorators whose
//! composed [`StrategyId`] must stay the base's verbatim.

use domain::time::Timestamp;
use events::StrategyId;
use sim::StrategyView;
use sim::action::{Action, ActionKind};
use sim::portfolio_state::PortfolioState;
use sim::strategy::Strategy;

/// An `ActionKind` is *exclusive* if it drives one of the single fold's
/// allocation/withdrawal slots (ADR 0051 §1 step 4) — at most ONE strategy in
/// a composition (the base) may emit it. Everything else moves wealth through
/// the runner's L1/L2/L3 seams (`Trade` pre-fold, `ExogenousDebit`/`Credit`
/// post-fold, `RegisterCashflowStream`/`StopCashflowStream`/
/// `ModifyCashflowStream` on the cashflow ledger, `SetHousingPosition`/
/// `RealizeHomeSaleGain` ledger annotations) and never conflicts, so an
/// intervention component composes with any base for free (ADR 0026 §4).
fn is_exclusive(kind: ActionKind) -> bool {
    match kind {
        ActionKind::Allocation | ActionKind::Withdrawal | ActionKind::AllocationByWeights => true,
        ActionKind::Trade
        | ActionKind::ExogenousDebit
        | ActionKind::ExogenousCredit
        | ActionKind::RegisterCashflowStream
        | ActionKind::StopCashflowStream
        | ActionKind::SetHousingPosition
        | ActionKind::RealizeHomeSaleGain
        | ActionKind::ModifyCashflowStream => false,
    }
}

/// An overlay component family that can stack onto a base strategy via
/// [`WithOverlay`]. The policy's cash mechanics come from its own [`Strategy`]
/// impl (`emits` / `init_path` / `act`); this trait adds only what the generic
/// combinator needs beyond that. Every hook defaults to the no-op that keeps a
/// pure cashflow-seam policy (annuity / life / DI / housing) byte-identical.
pub trait OverlayPolicy: Strategy {
    /// Prefix of the composed [`StrategyId`]:
    /// `"{ID_PREFIX}({base_id},{component_ids,})"`. These strings appear in run
    /// manifests — they are load-bearing and must never change for an existing
    /// family.
    const ID_PREFIX: &'static str;

    /// When `true`, the composed [`StrategyId`] is the BASE's verbatim even
    /// with components present — for pure rewrite decorators that must stay
    /// invisible in path logs / manifests. Default
    /// `false` (the prefix scheme above).
    const ID_TRANSPARENT: bool = false;

    /// Per-turn memo threaded from [`Self::pre_base_fold`] to
    /// [`Self::post_base_fold`]. `()` for policies that never wrap the fold.
    type FoldMemo: Default;

    /// Hook running directly after this component's `act` actions are appended,
    /// with the full turn action list so far (base + earlier components + this
    /// one). Default: no-op. The annuity family uses this for the 4bnu
    /// floor-awareness allocation rewrite; the flex sleeve re-routes the
    /// covered withdrawal attribution.
    fn post_act<V: StrategyView>(
        &self,
        _view: &V,
        _state: &Self::PathState,
        _t: Timestamp,
        _actions: &mut Vec<Action>,
    ) {
    }

    /// Act-time base-view masking (i7ry): the portfolio the BASE should size
    /// from this turn, or `None` to leave the view untouched (the default —
    /// no clone happens). The flex sleeve returns the portfolio with its cash
    /// bucket detached so the base plans against bucket-free wealth.
    /// `portfolio` is the portfolio as (possibly) masked by components earlier
    /// in the stack.
    fn base_act_portfolio(
        &self,
        _state: &Self::PathState,
        _portfolio: &PortfolioState,
    ) -> Option<PortfolioState> {
        None
    }

    /// Fold-wrap pre-hook (ADR 0068 §4 isolation): runs BEFORE the base's
    /// single fold, mutating `prior` (e.g. detaching a fixed sleeve the base
    /// must not rebalance / grow / draw) and capturing whatever the post-hook
    /// needs into the memo. Default: no-op, `FoldMemo::default()`.
    fn pre_base_fold<V: StrategyView>(
        &self,
        _state: &Self::PathState,
        _prior: &mut PortfolioState,
        _view: &V,
        _t: Timestamp,
    ) -> Self::FoldMemo {
        Self::FoldMemo::default()
    }

    /// Fold-wrap post-hook: runs AFTER the base's single fold, mutating `next`
    /// (e.g. reattach the sleeve, apply the gated draw + credit-back + refill).
    /// Default: no-op.
    fn post_base_fold<V: StrategyView>(
        &self,
        _state: &Self::PathState,
        _next: &mut PortfolioState,
        _memo: Self::FoldMemo,
        _view: &V,
        _t: Timestamp,
    ) {
    }
}

/// A base withdrawal+allocation strategy with zero-or-more stacked overlay
/// components of one family. Each present component contributes its actions
/// through the runner seam its family uses; the base still performs the single
/// fold (optionally wrapped by the components' pre/post hooks). When
/// `components` is empty, it is observationally the bare `Base`.
pub struct WithOverlay<Base: Strategy, P: OverlayPolicy> {
    base: Base,
    components: Vec<P>,
    id: StrategyId,
    emits: Vec<ActionKind>,
}

impl<Base: Strategy, P: OverlayPolicy> WithOverlay<Base, P> {
    /// Compose `base` with zero-or-more overlay `components` (an `Option` or a
    /// `Vec` both work). The `emits()` set is the base's, plus each component's
    /// kinds — which must all be **non-exclusive** (asserted): an overlay
    /// component moves wealth through the L1/L2/L3 seams, never through the
    /// fold's allocation/withdrawal slots (ADR 0026 §4 / ADR 0051; the check
    /// `Compose::try_new` used to own, ADR 0111). The components act in the
    /// order given; pass them in a stable order (e.g. Self_ then Partner) so
    /// the id + emitted action sequence are deterministic.
    pub fn new(base: Base, components: impl IntoIterator<Item = P>) -> Self {
        let components: Vec<P> = components.into_iter().collect();
        let mut emits: Vec<ActionKind> = base.emits().to_vec();
        for c in &components {
            for &k in c.emits() {
                assert!(
                    !is_exclusive(k),
                    "overlay component {:?} declares exclusive ActionKind {k:?}; \
                     only the base may drive the allocation/withdrawal channels \
                     (ADR 0026 §4)",
                    c.id()
                );
                if !emits.contains(&k) {
                    emits.push(k);
                }
            }
        }
        // Empty ⇒ the bare base's id (byte-identical anchor). Non-empty ⇒ the
        // per-component ids composed in order (a single component reproduces
        // the historical `prefix(base,component)` id verbatim) — unless the
        // family is ID_TRANSPARENT (a pure rewrite decorator keeps the base's
        // id, ADR 0103/0111).
        let id = if components.is_empty() || P::ID_TRANSPARENT {
            base.id()
        } else {
            let joined = components
                .iter()
                .map(|c| c.id().0.to_string())
                .collect::<Vec<_>>()
                .join(",");
            StrategyId(format!("{}({},{})", P::ID_PREFIX, base.id().0, joined).into())
        };
        Self {
            base,
            components,
            id,
            emits,
        }
    }

    /// Borrow the base strategy.
    pub fn base(&self) -> &Base {
        &self.base
    }

    /// Borrow the overlay components (empty when bare).
    pub fn components(&self) -> &[P] {
        &self.components
    }
}

impl<Base: Strategy, P: OverlayPolicy> Strategy for WithOverlay<Base, P> {
    fn forecast_sources(&self) -> Option<std::sync::Arc<sim::forecast_source::ForecastSources>> {
        self.base.forecast_sources()
    }

    fn funding_policy(&self) -> sim::portfolio_state::funding::FundingPolicy {
        self.base.funding_policy()
    }

    /// Base state + one component path-state per policy (parallel to
    /// `self.components`). Empty when bare.
    type PathState = (Base::PathState, Vec<P::PathState>);

    fn id(&self) -> StrategyId {
        self.id.clone()
    }

    fn emits(&self) -> &[ActionKind] {
        &self.emits
    }

    fn init_path<V: StrategyView>(&self, view: &V, seed: u64) -> Self::PathState {
        let component_states = self
            .components
            .iter()
            .map(|c| c.init_path(view, seed))
            .collect();
        (self.base.init_path(view, seed), component_states)
    }

    fn act<V: StrategyView>(
        &self,
        view: &V,
        state: &Self::PathState,
        t: Timestamp,
        seed: u64,
    ) -> Vec<Action> {
        // i7ry masking seam: a fold-owning component may mask the portfolio
        // the BASE sizes from (e.g. detach its sleeve bucket) — the same
        // wealth the wrapped fold below evolves. Components and `post_act`
        // hooks read the ORIGINAL view (the bucket must be visible to them).
        // No component masks (the default) ⇒ no clone, base reads `view`.
        let portfolio_view = view.portfolio();
        let mut masked: Option<PortfolioState> = None;
        for (c, cs) in self.components.iter().zip(state.1.iter()) {
            let current = masked.as_ref().unwrap_or(portfolio_view.state());
            let next = c.base_act_portfolio(cs, current);
            if next.is_some() {
                masked = next;
            }
        }
        // ADR 0051 step 3: base first, then each component in order (same
        // turn-start view), each followed by its `post_act` hook. When
        // `components` is empty the base's actions are returned unchanged →
        // byte-identical to the bare base.
        let mut actions = match &masked {
            Some(p) => {
                let shadow = view.with_portfolio(p);
                self.base.act(&shadow, &state.0, t, seed)
            }
            None => self.base.act(view, &state.0, t, seed),
        };
        for (c, cs) in self.components.iter().zip(state.1.iter()) {
            actions.extend(c.act(view, cs, t, seed));
            c.post_act(view, cs, t, &mut actions);
        }
        actions
    }

    /// What the month's events bring: the base's, then each component's in
    /// order (a life policy's proceeds, a disability benefit starting or
    /// stopping, a housing hedge following a forced move).
    fn events_bring<V: StrategyView>(
        &self,
        view: &V,
        state: &Self::PathState,
        t: Timestamp,
        seed: u64,
    ) -> Vec<Action> {
        let mut actions = self.base.events_bring(view, &state.0, t, seed);
        for (c, cs) in self.components.iter().zip(state.1.iter()) {
            actions.extend(c.events_bring(view, cs, t, seed));
        }
        actions
    }

    fn fold_portfolio<V: StrategyView>(
        &self,
        mut prior: PortfolioState,
        state: &Self::PathState,
        actions: &[Action],
        view: &V,
        t: Timestamp,
    ) -> PortfolioState {
        // Fold-wrap pre-hooks in component order (no-ops for cashflow-seam
        // families; the flex sleeve detaches its bucket + captures capacity).
        let memos: Vec<P::FoldMemo> = self
            .components
            .iter()
            .zip(state.1.iter())
            .map(|(c, cs)| c.pre_base_fold(cs, &mut prior, view, t))
            .collect();
        // ADR 0051 step 4 — the SINGLE shared fold, ALWAYS the base's. The
        // components never fold: their actions reach the portfolio through the
        // runner's overlay seams (L1 cashflow registration / L2 pre-fold trade
        // / L3 post-fold debit+credit) or through the post-hooks below.
        // Passing the combined `actions` is safe — the base's fold reads only
        // its own Allocation + Withdrawal.
        let mut next = self.base.fold_portfolio(prior, &state.0, actions, view, t);
        // Fold-wrap post-hooks in REVERSE (nesting) order.
        for ((c, cs), memo) in self.components.iter().zip(state.1.iter()).zip(memos).rev() {
            c.post_base_fold(cs, &mut next, memo, view, t);
        }
        next
    }
}

/// Builder-seam transparency (ADR 0111, formerly the hand-copied tzfe3v
/// forwarding block): the overlay owns no spending math — the ADR
/// 0080/0081-D1/0091 injections belong to the fold-owning base — so the
/// blanket `StrategySeams` impl in `sim::strategy` forwards each seam verbatim
/// to `self.base` via this accessor pair. The cached `id` and `emits` are
/// unchanged (the seams alter neither), so replacing the base in place is
/// sound.
impl<Base: Strategy, P: OverlayPolicy> sim::strategy::DecoratesStrategy for WithOverlay<Base, P> {
    type Base = Base;
    fn base(&self) -> &Base {
        &self.base
    }
    fn map_base(mut self, f: impl FnOnce(Base) -> Base) -> Self {
        self.base = f(self.base);
        self
    }
}

#[cfg(test)]
mod tests {
    // Behavioral contract tests ported from the retired `Compose` combinator
    // (ADR 0111): act order, inert-component identity, and the single-fold
    // no-double-count property, now asserted on THE combinator.
    use super::*;
    use domain::currency::{Currency, USD};
    use domain::id::AccountId;
    use domain::symbol::Symbol;
    use domain::time::{TimeRange, Timestamp};
    use rust_decimal::Decimal;
    use sim::action::{AllocationDecision, TradeDecision, TradeSide, WithdrawalDecision};
    use sim::view::SimView;
    use sim::{MockStrategy, PortfolioState};
    use std::collections::BTreeMap;
    use test_support::ts;

    /// Build a `SimView` over default-empty states with a given portfolio.
    /// Returns the owned states alongside; caller holds them for the view's
    /// lifetime.
    struct Env {
        log: events::EventLog,
        portfolio: PortfolioState,
        market: market::MarketState,
        cashflow: cashflow::CashflowState,
        preference: preference::PreferenceSnapshot,
        household: sim::HouseholdSnapshot,
        tax: sim::TaxState,
        horizon: TimeRange,
    }

    impl Env {
        fn new(portfolio: PortfolioState) -> Self {
            Self {
                log: events::EventLog::in_memory(),
                portfolio,
                market: market::MarketState::empty(),
                cashflow: cashflow::CashflowState::empty(),
                preference: preference::PreferenceSnapshot::default(),
                household: sim::HouseholdSnapshot::empty(),
                tax: sim::TaxState::default(),
                horizon: TimeRange::new(ts(2026, 1), 12),
            }
        }
        fn view(&self) -> SimView<'_> {
            SimView::new(
                &self.log,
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

    fn alloc_action(sf: f32) -> Action {
        Action::Allocation(AllocationDecision {
            stock_fraction: sf,
            per_account: BTreeMap::new(),
        })
    }

    fn withdrawal_action() -> Action {
        Action::Withdrawal(WithdrawalDecision::single_account_default(
            Currency::<USD>::new(Decimal::new(1_000, 0)),
            Currency::<USD>::new(Decimal::new(500, 0)),
            Currency::<USD>::new(Decimal::new(0, 0)),
        ))
    }

    fn trade_action() -> Action {
        Action::Trade(TradeDecision {
            account: AccountId::new(),
            symbol: Symbol::new("SYNTH_STOCKS"),
            side: TradeSide::Sell,
            quantity: 1.0,
            lot_id: None,
        })
    }

    fn mock(id: &str, action: Action) -> MockStrategy {
        MockStrategy::new(StrategyId(id.into()), action)
    }

    /// Test-only overlay family: any `MockStrategy` acts as a component with
    /// the default (no-op) hooks — exactly a cashflow-seam intervention shape.
    impl OverlayPolicy for MockStrategy {
        const ID_PREFIX: &'static str = "with_mock";
        type FoldMemo = ();
    }

    /// Test-double base with a REAL, observable fold: it credits `income`
    /// through the single `fold_accounts` pass (the ADR 0055 seam) exactly once
    /// per call, then reconciles. Lets the fold-once test detect a double-count
    /// (which would credit `income` twice). Emits a withdrawal so it has a
    /// non-empty `emits()` like a real wealth-owner.
    struct FoldingBase {
        income: f64,
    }
    impl Strategy for FoldingBase {
        type PathState = ();
        fn id(&self) -> StrategyId {
            StrategyId("folding-base".into())
        }
        fn init_path<V: StrategyView>(&self, _v: &V, _s: u64) {}
        fn emits(&self) -> &[ActionKind] {
            // Borrow a 'static slice — emits() returns &[ActionKind].
            const E: &[ActionKind] = &[ActionKind::Withdrawal];
            E
        }
        fn act<V: StrategyView>(&self, _v: &V, _s: &(), _t: Timestamp, _seed: u64) -> Vec<Action> {
            vec![withdrawal_action()]
        }
        fn fold_portfolio<V: StrategyView>(
            &self,
            prior: PortfolioState,
            _s: &(),
            _actions: &[Action],
            _v: &V,
            _t: Timestamp,
        ) -> PortfolioState {
            use sim::portfolio_state::AccountFold;
            let mut next = prior;
            let empty_pa: BTreeMap<AccountId, f32> = BTreeMap::new();
            let empty_attr: BTreeMap<AccountId, Currency<USD>> = BTreeMap::new();
            // Single fold pass: credit `income`, no withdrawal, no return.
            // Aggregate ending balance = prior + income (the strategy's
            // monolithic scalar; single-account absorbs it verbatim).
            next.fold_accounts(AccountFold {
                at: _t.date(),
                aggregate_ending_balance: next.total_balance() + self.income,
                stock_fraction: next.aggregate_stock_fraction(),
                per_account_stock_fraction: &empty_pa,
                returns_a: 0.0,
                returns_b: 0.0,
                withdrawal_total: 0.0,
                attribution: &empty_attr,
                income: self.income,
            });
            next
        }
    }

    // --- Construction-time exclusive-kind rejection (ADR 0026 §4) ------------

    #[test]
    #[should_panic(expected = "exclusive ActionKind")]
    fn allocation_emitting_component_is_rejected_at_construction() {
        // A component may not drive the allocation channel — only the base
        // folds it (formerly Compose::try_new's ConflictingEmitter).
        let _ = WithOverlay::new(
            mock("base-wd", withdrawal_action()),
            [mock("alloc-component", alloc_action(0.4))],
        );
    }

    #[test]
    #[should_panic(expected = "exclusive ActionKind")]
    fn withdrawal_emitting_component_is_rejected_at_construction() {
        let _ = WithOverlay::new(
            mock("base-alloc", alloc_action(0.6)),
            [mock("wd-component", withdrawal_action())],
        );
    }

    #[test]
    fn seam_emitting_component_composes_with_any_base() {
        // An annuity-like component (emits Trade — the L2 seam) composes with
        // an allocation base for free; emits() is the union.
        let composed = WithOverlay::new(
            mock("alloc", alloc_action(0.6)),
            [mock("annuity", trade_action())],
        );
        assert!(composed.emits().contains(&ActionKind::Allocation));
        assert!(composed.emits().contains(&ActionKind::Trade));
        assert_eq!(composed.emits().len(), 2);
    }

    // --- act() declared order + emission assembly ----------------------------

    #[test]
    fn act_runs_base_then_component_in_declared_order() {
        let composed = WithOverlay::new(
            mock("alloc", alloc_action(0.6)),
            [mock("trade", trade_action())],
        );
        let env = Env::new(PortfolioState::new(100_000.0, 0.6));
        let view = env.view();
        let state = composed.init_path(&view, 0);
        let actions = composed.act(&view, &state, ts(2026, 1), 0);
        assert_eq!(actions.len(), 2);
        // Base (allocation) first, then component (trade).
        assert_eq!(actions[0].kind(), ActionKind::Allocation);
        assert_eq!(actions[1].kind(), ActionKind::Trade);
    }

    // --- zero components == bare strategy (byte-identical anchor) ------------

    // MockStrategy PathState is `()`; the unit `let` bindings are the
    // structurally-correct init_path → act → fold shape real callers use.
    #[allow(clippy::let_unit_value)]
    #[test]
    fn empty_overlay_equals_bare_base_act_fold_and_id() {
        let base_action = withdrawal_action();
        let bare = mock("base", base_action.clone());
        let composed: WithOverlay<MockStrategy, MockStrategy> =
            WithOverlay::new(mock("base", base_action.clone()), None);

        assert_eq!(bare.id(), composed.id(), "empty overlay keeps the bare id");

        let env = Env::new(PortfolioState::new(100_000.0, 0.6));
        let view = env.view();

        // act(): identical (no component contributes actions).
        let bare_state = bare.init_path(&view, 7);
        let composed_state = composed.init_path(&view, 7);
        let bare_actions = bare.act(&view, &bare_state, ts(2026, 1), 7);
        let composed_actions = composed.act(&view, &composed_state, ts(2026, 1), 7);
        assert_eq!(bare_actions, composed_actions);

        // fold_portfolio(): identical (delegated verbatim to base).
        let prior = PortfolioState::new(100_000.0, 0.6);
        let bare_fold = bare.fold_portfolio(
            prior.clone(),
            &bare_state,
            &bare_actions,
            &view,
            ts(2026, 1),
        );
        let composed_fold = composed.fold_portfolio(
            prior.clone(),
            &composed_state,
            &composed_actions,
            &view,
            ts(2026, 1),
        );
        assert_eq!(bare_fold, composed_fold);
        assert_eq!(
            composed_fold, prior,
            "identity fold preserved through the overlay"
        );
    }

    // --- the single shared fold applies ONCE (no double-count) ---------------

    #[test]
    fn overlay_folds_once_no_double_count() {
        // FoldingBase credits $1,000 income through the one `fold_accounts`
        // pass. Compose it with an intervention component (emits a Trade — the
        // L2 seam, which the runner applies pre-fold, NOT in fold_portfolio).
        // The composed fold must credit income EXACTLY once: a double-fold
        // (e.g. if the component also folded) would yield +$2,000.
        let income = 1_000.0;
        let composed = WithOverlay::new(FoldingBase { income }, [mock("annuity", trade_action())]);

        let env = Env::new(PortfolioState::new(100_000.0, 0.5));
        let view = env.view();
        let state = composed.init_path(&view, 0);
        let actions = composed.act(&view, &state, ts(2026, 1), 0);

        let prior = PortfolioState::new(100_000.0, 0.5);
        let folded = composed.fold_portfolio(prior, &state, &actions, &view, ts(2026, 1));

        // Exactly ONE income credit: 100_000 + 1_000 = 101_000 (not 102_000).
        assert!(
            (folded.total_balance() - 101_000.0).abs() < 1e-6,
            "expected single income credit (101_000); got {} — a value of \
             102_000 would mean the component double-folded",
            folded.total_balance()
        );
    }

    #[test]
    fn overlay_fold_equals_single_bare_base_fold() {
        // Stronger statement of "folds once": the composed fold is byte-equal
        // to ONE application of the bare base's fold (a default-hook component
        // contributes no fold at all).
        let income = 2_500.0;
        let composed = WithOverlay::new(FoldingBase { income }, [mock("annuity", trade_action())]);
        let bare = FoldingBase { income };

        let env = Env::new(PortfolioState::new(50_000.0, 0.4));
        let view = env.view();
        let prior = PortfolioState::new(50_000.0, 0.4);

        let bare_state = ();
        let bare_fold = bare.fold_portfolio(prior.clone(), &bare_state, &[], &view, ts(2026, 1));

        let composed_state = composed.init_path(&view, 0);
        let composed_fold =
            composed.fold_portfolio(prior, &composed_state, &[], &view, ts(2026, 1));

        assert_eq!(
            bare_fold, composed_fold,
            "composed fold must equal a single bare-base fold (no extra fold from the component)"
        );
    }
}
