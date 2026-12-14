//! `FlexSleevePolicy` — the drawdown-contingent flex-defense sleeve mechanics
//! component (kptq3a).
//!
//! A USD-cash sleeve sized to `N` years of the household's FLEX plan that pays
//! the flex plan ONLY while the risk portfolio is in drawdown, and refills to
//! target ONLY at/above its high-water mark. Two pieces per turn (the same
//! two-leg split as the FX-hedge replenishment, ADR 0068 §3):
//!
//! 1. [`Self::act`] (pre-fold): update the risk-sleeve return index + HWM and
//!    gate the turn. On a refill turn, emit a pre-fold `Action::Trade` `Sell`
//!    of the funding account for the top-up USD (so the runner realizes US/CA
//!    gains through the tax seam) and stash the planned top-up in the
//!    [`FlexSleevePathState`].
//! 2. The compose fold then draws the gated flex from the bucket
//!    ([`PortfolioState::draw_usd_from_hedge_bucket`]) and credits the stashed
//!    top-up via [`PortfolioState::credit_cad_cash_bucket`] (USD arm — the
//!    USD-out leg already landed via the pre-fold sale).
//!
//! **The drawdown trigger is parameter-free and flow-immune.** A raw
//! portfolio-VALUE high-water mark is polluted by flows — contributions mask
//! crashes during accumulation, and withdrawals make decumulation permanently
//! "in drawdown", collapsing the rule to a plain spend-down bucket (the
//! Estrada placebo the kptq3a priors warn about). So the trigger tracks the
//! risk sleeve's RETURN index: each turn the index compounds the
//! allocation-weighted market return `1 + w·r_eq + (1−w)·r_bd` (with `w` the
//! bucket-free portfolio's stock fraction observed at the END of the previous
//! turn — the weights those returns actually acted on), and "in drawdown"
//! means the index sits strictly below its running maximum. No new tunable
//! parameters (the standing rule): `N` is the only searched dim.
//!
//! With `flex_years <= 0` the composition does not construct a
//! `FlexSleevePolicy` at all (the composition holds `Option<…>`), so no
//! `Action` is emitted, no bucket is created, and the path is byte-identical
//! to the bare base — the machinery-matched control bar (vgthrv rule).

use std::cell::Cell;

use domain::account_type::AccountType;
use domain::id::AccountId;
use domain::symbol::Symbol;
use domain::time::Timestamp;
use events::StrategyId;
use sim::StrategyView;
use sim::action::{Action, ActionKind, TradeDecision, TradeSide};
use sim::portfolio_state::PortfolioState;
use sim::strategy::Strategy;

/// When the sleeve may be drawn from / refilled (kptq3a experiment design).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SleeveGate {
    /// The split-dial arm: draw ONLY while the risk-sleeve return index is
    /// strictly below its high-water mark; refill to target ONLY at/above it.
    /// The two legs are mutually exclusive by construction.
    DrawdownContingent,
    /// The path-independent placebo control (Sharpe/Dybvig prior): draw every
    /// turn and refill to target every turn — the same machinery with the
    /// contingent rule removed. `split-dial − unconditional` isolates the
    /// HWM rule's marginal value from the generic safe-sleeve effect.
    Unconditional,
}

/// Per-path state: the bucket's stable [`AccountId`], the one-slot top-up memo
/// (consumed by the compose fold the same turn — the annuity/DI `Cell`
/// precedent), and the drawdown-trigger state (return index, HWM, previous
/// turn's risk weights). `act` always precedes `fold` within a turn, and runs
/// exactly once per turn, so the `Cell` updates are sound and CRN-stable.
#[derive(Debug)]
pub struct FlexSleevePathState {
    /// The flex-defense bucket's account id — path-stable.
    pub bucket_id: AccountId,
    /// The USD the most recent `act` planned to sell-and-credit into the
    /// bucket this turn (0.0 on non-refill turns). Set in `act`, read+cleared
    /// by the compose fold.
    pub planned_topup_usd: Cell<f64>,
    /// Is THIS turn's draw gate open? Set in `act` (after the index update),
    /// read by the compose fold + the act-time attribution rewrite.
    pub draw_gate_open: Cell<bool>,
    /// The risk sleeve's cumulative return index (flow-immune; starts at 1.0).
    pub risk_index: Cell<f64>,
    /// Running maximum of `risk_index` (the high-water mark).
    pub high_water_mark: Cell<f64>,
    /// The bucket-free portfolio's stock fraction observed at the END of the
    /// previous turn's `act` — the weights this turn's returns acted on.
    pub prev_stock_fraction: Cell<f64>,
    /// This turn's (essential, flex) plan in USD as `act` read it at the
    /// month's opening. The fold carries out the month as decided: a death
    /// or a disability drawn since does not change what the sleeve pays.
    pub decided_targets_usd: Cell<(f64, f64)>,
}

/// The flex-defense sleeve mechanics component. Carries the sleeve size `N`
/// (years of the flex plan) and the gate mode (split-dial arm vs the
/// unconditional placebo control).
pub struct FlexSleevePolicy {
    /// Sleeve size in years of the household's flex plan (the searched `N`).
    flex_years: f64,
    /// Draw/refill gating (the experiment's treatment axis).
    gate: SleeveGate,
    emits: Vec<ActionKind>,
}

impl FlexSleevePolicy {
    /// Construct the component. The composition short-circuits
    /// `flex_years <= 0` before constructing, so callers pass `N > 0`.
    pub fn new(flex_years: f64, gate: SleeveGate) -> Self {
        Self {
            flex_years,
            gate,
            emits: vec![ActionKind::Trade],
        }
    }

    /// The sleeve size in years (the searched `N`). Exposed for tests.
    pub fn flex_years(&self) -> f64 {
        self.flex_years
    }

    /// The gate mode. Exposed for tests.
    pub fn gate(&self) -> SleeveGate {
        self.gate
    }

    /// The TARGET sleeve size THIS turn, in USD: `N` years of the household's
    /// flex plan, read from the SAME per-month projection the scorer's
    /// flex-shortfall target side reads (`flex_per_month`, USD numéraire). A
    /// household with no flex plan yields `0.0` ⇒ no sleeve — nothing to
    /// defend, the honest outcome.
    fn target_usd<V: StrategyView>(&self, view: &V, t: Timestamp) -> f64 {
        self.flex_years * 12.0 * flex_usd_per_month(view, t)
    }

    /// This turn's USD flex need the sleeve defends (the gated-draw amount).
    /// Public so the [`WithFlexDefenseSleeve`](super::compose) fold reads the
    /// SAME projection the sleeve was sized from.
    pub fn flex_usd_due<V: StrategyView>(&self, view: &V, t: Timestamp) -> f64 {
        flex_usd_per_month(view, t)
    }

    /// Advance the drawdown trigger one turn: compound the risk-sleeve return
    /// index by the allocation-weighted market return, raise the HWM, and gate
    /// the turn. Returns `(draw_open, refill_open)`. Mutates only the
    /// path-state `Cell`s — called exactly once per turn from `act`.
    fn advance_trigger<V: StrategyView>(
        &self,
        view: &V,
        state: &FlexSleevePathState,
    ) -> (bool, bool) {
        let r_eq = view
            .market()
            .latest_return_f64(&Symbol::new("SYNTH_STOCKS"))
            .unwrap_or(0.0);
        let r_bd = view
            .market()
            .latest_return_f64(&Symbol::new("SYNTH_BONDS"))
            .unwrap_or(0.0);
        let w = state.prev_stock_fraction.get().clamp(0.0, 1.0);
        let growth = (1.0 + w * r_eq + (1.0 - w) * r_bd).max(f64::MIN_POSITIVE);
        let idx = state.risk_index.get() * growth;
        state.risk_index.set(idx);
        let hwm = state.high_water_mark.get().max(idx);
        state.high_water_mark.set(hwm);
        // Strictly below the HWM = in drawdown. Exact float compare: a turn
        // that SETS the HWM has idx == hwm bit-for-bit (`max` copies it).
        let in_drawdown = idx < hwm;
        match self.gate {
            SleeveGate::DrawdownContingent => (in_drawdown, !in_drawdown),
            SleeveGate::Unconditional => (true, true),
        }
    }
}

/// The household's flex plan THIS month, in USD numéraire — the same
/// `flex_per_month` accessor family the scorer's flex-shortfall target reads,
/// so the sleeve defends exactly what the axes measure.
fn flex_usd_per_month<V: StrategyView>(view: &V, t: Timestamp) -> f64 {
    use cashflow::schedule::YearMonth;
    use cashflow::view::MfnWindow;

    let origin = YearMonth::from_date(t.date());
    let window = MfnWindow::from_origin(origin, 1);
    view.cashflow()
        .flex_per_month(window)
        .first()
        .copied()
        .unwrap_or(0.0)
        .max(0.0)
}

/// The household's essential plan THIS month, in USD numéraire.
fn essential_usd_per_month<V: StrategyView>(view: &V, t: Timestamp) -> f64 {
    use cashflow::schedule::YearMonth;
    use cashflow::view::MfnWindow;

    let window = MfnWindow::from_origin(YearMonth::from_date(t.date()), 1);
    view.cashflow()
        .essential_per_month(window)
        .first()
        .copied()
        .unwrap_or(0.0)
}

/// Pick the funding account for a refill sale: largest-balance taxable
/// account, falling back to the largest account of ANY type — EXCLUDING the
/// sleeve itself, every `Cash`/overlay-managed account (an overlay bucket
/// must never fund another overlay's top-up) and every account the funding
/// policy reserves. Deterministic tie-break by `AccountId`.
fn choose_funding_account_id(
    portfolio: &PortfolioState,
    bucket_id: AccountId,
) -> Option<AccountId> {
    let taxable = |t: AccountType| matches!(t, AccountType::Taxable | AccountType::CaNonRegistered);
    let excluded = |id: &AccountId, a: &sim::portfolio_state::RuntimeAccount| {
        *id == bucket_id
            || a.account_type == AccountType::Cash
            || a.overlay_managed
            || !portfolio.can_fund(id)
    };
    let by_balance =
        |(ia, a): &(&AccountId, &sim::portfolio_state::RuntimeAccount),
         (ib, b): &(&AccountId, &sim::portfolio_state::RuntimeAccount)| {
            a.balance()
                .partial_cmp(&b.balance())
                .unwrap_or(std::cmp::Ordering::Equal)
                .then(ia.cmp(ib))
        };
    portfolio
        .accounts()
        .filter(|(id, a)| !excluded(id, a) && taxable(a.account_type) && a.balance() > 0.0)
        .max_by(by_balance)
        .or_else(|| {
            portfolio
                .accounts()
                .filter(|(id, a)| !excluded(id, a) && a.balance() > 0.0)
                .max_by(by_balance)
        })
        .map(|(id, _)| *id)
}

/// Build the pre-fold `Sell` trades for `amount_usd` dollars from
/// `account_id`, proportional across its equity + bond sleeves at the
/// synthetic per-sleeve price (ADR 0041). Empty when `amount <= 0` or the
/// account is degenerate.
fn funding_sell_trades(
    portfolio: &PortfolioState,
    account_id: AccountId,
    amount_usd: f64,
) -> Vec<Action> {
    if amount_usd <= 0.0 {
        return Vec::new();
    }
    let Some(account) = portfolio.account(&account_id) else {
        return Vec::new();
    };
    let bal = account.balance();
    if bal <= 0.0 {
        return Vec::new();
    }
    let funded = amount_usd.min(bal);
    let eq_frac = account.equity.value() / bal;
    let eq_dollars = funded * eq_frac;
    let bd_dollars = funded - eq_dollars;

    let mut trades = Vec::new();
    if eq_dollars > 0.0 {
        let eq_shares: f64 = account.equity.pricing_units();
        if eq_shares > 0.0 && account.equity.value() > 0.0 {
            let price = account.equity.value() / eq_shares;
            trades.push(Action::Trade(TradeDecision {
                account: account_id,
                symbol: Symbol::new("SYNTH_STOCKS"),
                side: TradeSide::Sell,
                quantity: eq_dollars / price,
                lot_id: None,
            }));
        }
    }
    if bd_dollars > 0.0 {
        let bd_shares: f64 = account.bond.pricing_units();
        if bd_shares > 0.0 && account.bond.value() > 0.0 {
            let price = account.bond.value() / bd_shares;
            trades.push(Action::Trade(TradeDecision {
                account: account_id,
                symbol: Symbol::new("SYNTH_BONDS"),
                side: TradeSide::Sell,
                quantity: bd_dollars / price,
                lot_id: None,
            }));
        }
    }
    trades
}

impl Strategy for FlexSleevePolicy {
    type PathState = FlexSleevePathState;

    fn id(&self) -> StrategyId {
        let gate = match self.gate {
            SleeveGate::DrawdownContingent => "hwm",
            SleeveGate::Unconditional => "uncond",
        };
        StrategyId(format!("flex_sleeve_{:.3}y_{gate}", self.flex_years).into())
    }

    fn emits(&self) -> &[ActionKind] {
        &self.emits
    }

    fn init_path<V: StrategyView>(&self, view: &V, _seed: u64) -> Self::PathState {
        FlexSleevePathState {
            bucket_id: AccountId::new(),
            planned_topup_usd: Cell::new(0.0),
            draw_gate_open: Cell::new(false),
            risk_index: Cell::new(1.0),
            high_water_mark: Cell::new(1.0),
            // No bucket exists at init, so the aggregate IS the risk sleeve.
            prev_stock_fraction: Cell::new(
                view.portfolio().state().aggregate_stock_fraction() as f64
            ),
            decided_targets_usd: Cell::new((0.0, 0.0)),
        }
    }

    fn act<V: StrategyView>(
        &self,
        view: &V,
        state: &Self::PathState,
        t: Timestamp,
        _seed: u64,
    ) -> Vec<Action> {
        // Default: no top-up this turn (clear any prior plan so the fold never
        // re-credits on a non-refill turn).
        state.planned_topup_usd.set(0.0);
        state
            .decided_targets_usd
            .set((essential_usd_per_month(view, t), self.flex_usd_due(view, t)));

        let (draw_open, refill_open) = self.advance_trigger(view, state);
        state.draw_gate_open.set(draw_open);

        let portfolio_view = view.portfolio();
        let portfolio = portfolio_view.state();

        // Record the weights this turn's allocation will carry into next
        // turn's returns: the bucket-FREE portfolio's emergent stock fraction.
        // (The bucket is 100% bond-sleeve cash, so subtract it from the bond
        // side of the aggregate.)
        state
            .prev_stock_fraction
            .set(bucket_free_stock_fraction(portfolio, &state.bucket_id));

        if !refill_open {
            return Vec::new();
        }
        let target_usd = self.target_usd(view, t);
        let current_usd = portfolio.hedge_bucket_native_balance(&state.bucket_id);
        // On an Unconditional turn the fold BOTH draws and refills; size the
        // top-up to restore the post-draw balance to target so the sleeve is
        // value-stationary at target. On a DrawdownContingent refill turn the
        // draw gate is closed (mutually exclusive), so the preview is 0.
        let expected_draw = if draw_open {
            portfolio.preview_usd_from_hedge_bucket(&state.bucket_id, self.flex_usd_due(view, t))
        } else {
            0.0
        };
        let topup_usd = target_usd - (current_usd - expected_draw);
        if topup_usd <= 0.0 {
            return Vec::new(); // at/above target (e.g. flex plan shrank)
        }
        let Some(funding) = choose_funding_account_id(portfolio, state.bucket_id) else {
            return Vec::new(); // nothing to sell ⇒ can't refill this turn
        };
        let trades = funding_sell_trades(portfolio, funding, topup_usd);
        if trades.is_empty() {
            return Vec::new();
        }
        // Record what the fold should credit the bucket (the USD actually
        // fundable — capped at the funding account's balance, matching
        // `funding_sell_trades`).
        let fundable_usd = portfolio
            .account(&funding)
            .map(|a| topup_usd.min(a.balance()))
            .unwrap_or(0.0);
        state.planned_topup_usd.set(fundable_usd);
        trades
    }

    fn fold_portfolio<V: StrategyView>(
        &self,
        prior: PortfolioState,
        _state: &Self::PathState,
        _actions: &[Action],
        _view: &V,
        _t: Timestamp,
    ) -> PortfolioState {
        // Unreachable in composition: `WithFlexDefenseSleeve` owns the fold.
        // Identity for trait-completeness / direct unit use.
        prior
    }
}

/// The bucket-FREE portfolio's stock fraction — the risk sleeve's weights for
/// the return-index trigger. The bucket is 100% bond-sleeve cash, so its value
/// is subtracted from the bond side of the aggregate.
fn bucket_free_stock_fraction(portfolio: &PortfolioState, bucket_id: &AccountId) -> f64 {
    let total = portfolio.total_balance();
    let bucket = portfolio.hedge_bucket_native_balance(bucket_id);
    let risk_total = total - bucket;
    if risk_total <= 0.0 {
        return 0.0;
    }
    let aggregate_equity = portfolio.aggregate_stock_fraction() as f64 * total;
    (aggregate_equity / risk_total).clamp(0.0, 1.0)
}

// ============================================================================
// OverlayPolicy — the fold-owning sleeve seams (ADR 0111; formerly the
// hand-rolled `WithFlexDefenseSleeve` Strategy impl in flex_sleeve/compose.rs)
// ============================================================================

/// Per-turn fold memo threaded from [`OverlayPolicy::pre_base_fold`] to
/// [`OverlayPolicy::post_base_fold`]: the detached bucket plus the base fold's
/// funding capacity and the month's essential/flex targets — the inputs to the
/// substitutive credit bound (t1zb, transposed: the base drains essential →
/// flexible, so its refundable duplicate outlay toward the covered FLEX slice
/// is what its capacity exceeds the essential target + uncovered flex need by).
#[derive(Debug, Default)]
pub struct FlexSleeveFoldMemo {
    /// The sleeve detached from `prior` before the base fold (`None` ⇒ no
    /// bucket yet; the refill credit mints it).
    detached: Option<(f64, domain::currency::CurrencyFacet)>,
    /// Pre-fold bucket-free balance + this turn's net income.
    funding_capacity: f64,
    essential_target_usd: f64,
    flex_target_usd: f64,
}

impl crate::overlay::OverlayPolicy for FlexSleevePolicy {
    const ID_PREFIX: &'static str = "with_flex_sleeve";

    type FoldMemo = FlexSleeveFoldMemo;

    /// i7ry: the base SIZES from the bucket-FREE wealth — the same wealth the
    /// wrapped fold evolves. The sleeve component and the attribution rewrite
    /// read the ORIGINAL view (the bucket must be visible to them).
    fn base_act_portfolio(
        &self,
        state: &Self::PathState,
        portfolio: &PortfolioState,
    ) -> Option<PortfolioState> {
        let mut bucket_free = portfolio.clone();
        let _ = bucket_free.detach_hedge_bucket(&state.bucket_id);
        Some(bucket_free)
    }

    /// Runs after the sleeve's `act` (which set `draw_gate_open` via
    /// `advance_trigger` and planned the refill sale). Both the act-time
    /// preview here and the fold's draw read the SAME pre-draw bucket balance
    /// (the pre-fold sale debits only the funding account), so the attribution
    /// matches the actual draw.
    fn post_act<V: StrategyView>(
        &self,
        view: &V,
        state: &Self::PathState,
        t: Timestamp,
        actions: &mut Vec<Action>,
    ) {
        rewrite_withdrawal_attribution_for_gated_draw(actions, self, state, view, t);
    }

    /// Detach the fixed sleeve before the base fold (ADR 0068 §4 isolation —
    /// the base must not rebalance / grow / draw it) and capture the credit
    /// bounds' inputs.
    fn pre_base_fold<V: StrategyView>(
        &self,
        state: &Self::PathState,
        prior: &mut PortfolioState,
        view: &V,
        t: Timestamp,
    ) -> Self::FoldMemo {
        let detached = prior.detach_hedge_bucket(&state.bucket_id);
        // The month's actual pay; the spending it was decided on.
        let (funding_capacity, essential_target_usd, flex_target_usd) = {
            use cashflow::schedule::YearMonth;
            use cashflow::view::MfnWindow;
            let window = MfnWindow::from_origin(YearMonth::from_date(t.date()), 1);
            let income = view.cashflow().net_income_at_mfn(window)[0].max(0.0);
            let (essential, flex) = state.decided_targets_usd.get();
            (prior.total_balance().max(0.0) + income, essential, flex)
        };
        FlexSleeveFoldMemo {
            detached,
            funding_capacity,
            essential_target_usd,
            flex_target_usd,
        }
    }

    /// Reattach the sleeve at its pre-fold native value (no market growth — a
    /// fixed sleeve), apply the gated USD→USD flex FIRST-DRAW, credit back the
    /// base fold's actual duplicate outlay, and top the sleeve up by the leg
    /// `act` planned this turn.
    fn post_base_fold<V: StrategyView>(
        &self,
        state: &Self::PathState,
        next: &mut PortfolioState,
        memo: Self::FoldMemo,
        _view: &V,
        t: Timestamp,
    ) {
        // Reattach (`None` ⇒ no bucket yet; the refill credit below mints it).
        if let Some((native, currency)) = memo.detached {
            next.reattach_hedge_bucket(state.bucket_id, native, currency);
        }

        // ---- Gated USD→USD flex FIRST-DRAW -----------------------------------
        // Pay this turn's flex plan from the sleeve, BEFORE any risk asset
        // funds it — ONLY when the draw gate opened this turn (in drawdown for
        // the split-dial arm; every turn for the unconditional control). The
        // base fold already drew the full withdrawal from risk assets, so we
        // credit back what the base actually outlaid toward the covered slice
        // (the bounds below) — the sleeve, not risk wealth, paid it.
        let released = if state.draw_gate_open.get() {
            let flex_due = state.decided_targets_usd.get().1;
            next.draw_usd_from_hedge_bucket(state.bucket_id, flex_due)
        } else {
            0.0
        };
        // t1zb+prn2 transposed to flex: refund ONLY the base fold's actual
        // duplicate outlay — `min` of:
        // 1. RECEIPT bound, `released − unapplied`: withdrawal dollars the
        //    multi-account folds reported as reducing no account.
        // 2. SUBSTITUTIVE bound, `released − ((E_target + F_target) −
        //    capacity)+`: the base drains essentials first, then flex; the
        //    sleeve pays the covered flex FIRST within flex, so the base's
        //    refundable duplicate is only what its capacity exceeds the
        //    essential target + uncovered flex need by. Funded turns refund
        //    the full coverage; depleted turns refund 0.
        let unapplied = next.unapplied_attribution();
        let receipt_bound = (released - unapplied).max(0.0);
        let substitutive_bound = (released
            - ((memo.essential_target_usd + memo.flex_target_usd) - memo.funding_capacity)
                .max(0.0))
        .clamp(0.0, released);
        let credit = receipt_bound.min(substitutive_bound);
        if credit > 0.0 {
            match largest_non_bucket_account(next, state.bucket_id) {
                Some(funding) => next.credit_usd_to_account(&funding, credit, t.date()),
                None => debug_assert!(
                    false,
                    "kptq3a: positive sleeve credit-back ({credit}) with no \
                     non-bucket account to receive it"
                ),
            }
        }

        // ---- Refill credit (the bucket-in leg) --------------------------------
        // Top the sleeve up by the leg `act` planned this turn (the USD-out leg
        // already landed via the pre-fold sale). A no-op on a non-refill turn
        // (`planned_topup_usd == 0`).
        let topup_usd = state.planned_topup_usd.get();
        if topup_usd > 0.0 {
            next.credit_cad_cash_bucket(
                state.bucket_id,
                topup_usd,
                domain::currency::CurrencyFacet::Usd,
            );
            state.planned_topup_usd.set(0.0);
        }
    }
}

/// The largest-balance non-bucket account in `state` — the destination for the
/// USD the sleeve released by funding the flex (sa3m §3 pattern). Excludes any
/// `Cash`-type account (the sleeve itself / other overlay buckets).
/// Deterministic tie-break by `AccountId`. No balance > 0 filter (prn2: the
/// base fold may have drained the account to exactly zero; the credit-back
/// must still land there).
fn largest_non_bucket_account(state: &PortfolioState, bucket_id: AccountId) -> Option<AccountId> {
    state
        .accounts()
        .filter(|(id, a)| **id != bucket_id && a.account_type != AccountType::Cash)
        .max_by(|(ia, a), (ib, b)| {
            a.balance()
                .partial_cmp(&b.balance())
                .unwrap_or(std::cmp::Ordering::Equal)
                .then(ia.cmp(ib))
        })
        .map(|(id, _)| *id)
}

/// Re-route the SLEEVE-COVERED flex to the `Cash` bucket account in the turn's
/// `Withdrawal` `per_account_attribution` (sa3m §3 realization fix, transposed
/// to flex) and BUMP `wd.flexible` toward the month's flex target by the
/// previewed coverage (z4e3 transposed): the base sizes from bucket-FREE
/// wealth (i7ry), so on drawdown turns its flex clamps below plan even while
/// the sleeve pays it — the scorer reads realized flex from `wd.flexible`, and
/// without the bump the sleeve's defense would score as a shortfall. Routing
/// the covered amount to the bucket (a `Cash` account → no step-4a
/// realization) means only the uncovered portion realizes gains. Essential /
/// disc are unchanged, and `sum(attribution) == total` holds against the
/// bumped total. A no-op when the draw gate is closed or nothing is covered.
fn rewrite_withdrawal_attribution_for_gated_draw<V: StrategyView>(
    actions: &mut [Action],
    sleeve: &FlexSleevePolicy,
    ss: &FlexSleevePathState,
    view: &V,
    t: Timestamp,
) {
    use domain::currency::{Currency, USD};
    use rust_decimal::Decimal;
    use sim::account_routing::proportional_by_balance_excluding;
    use std::collections::BTreeSet;

    if !ss.draw_gate_open.get() {
        return;
    }
    let portfolio = view.portfolio();
    let state = portfolio.state();
    let skip: BTreeSet<_> = std::iter::once(ss.bucket_id).collect();

    // What this turn's fold will draw from the sleeve (read-only preview;
    // matches the fold's actual draw — both read the same pre-draw balance).
    let flex_target_usd = sleeve.flex_usd_due(view, t);
    let covered_usd = state
        .preview_usd_from_hedge_bucket(&ss.bucket_id, flex_target_usd)
        .max(0.0);
    if covered_usd <= 0.0 {
        return;
    }

    for action in actions.iter_mut() {
        let Action::Withdrawal(wd) = action else {
            continue;
        };
        // z4e3 transposed: bump the realized flex by the previewed coverage,
        // capped at the month's flex target — zero when the base is unclamped;
        // never counts coverage beyond the plan.
        let flexible_b = wd.flexible.to_f64_lossy();
        let bump = (flex_target_usd - flexible_b).max(0.0).min(covered_usd);
        let flexible_dec = wd.flexible.amount() + Currency::<USD>::from_f64(bump).amount();
        let total =
            Currency::<USD>::new(wd.essential.amount() + flexible_dec + wd.discretionary.amount());
        let total_f64 = total.to_f64_lossy();
        if total_f64 <= 0.0 {
            continue;
        }
        // Cap the sleeve's share at the total; the residual funds from the
        // non-bucket accounts, numéraire-weighted.
        let covered = covered_usd.min(total_f64);
        let uncovered = (total_f64 - covered).max(0.0);
        let split =
            proportional_by_balance_excluding(state, Currency::<USD>::from_f64(uncovered), &skip);
        // Dry edge: an uncovered remainder with no non-bucket account to fund
        // it — leave the base attribution untouched (forcing a bucket-only
        // attribution would break the sum invariant).
        if uncovered > 0.0 && split.is_empty() {
            continue;
        }
        let mut attribution = split;
        // Route the COVERED portion to the bucket as the residual
        // `total − Σ(split)` so the attribution sums to `total` EXACTLY
        // (Decimal), honoring the `WithdrawalDecision::new` invariant.
        let split_sum: Decimal = attribution.values().map(|c| c.amount()).sum();
        let bucket_dec = total.amount() - split_sum;
        if bucket_dec > Decimal::ZERO {
            attribution.insert(ss.bucket_id, Currency::<USD>::new(bucket_dec));
        }
        let rebuilt = sim::action::WithdrawalDecision::new(
            wd.essential,
            Currency::<USD>::new(flexible_dec),
            wd.discretionary,
            attribution,
        )
        .with_prescribed_discretionary(wd.prescribed_discretionary)
        // Carry the income offset (rtc6sq): the sleeve re-routes WHICH account
        // funds flex, not how much income covers consumption — `new` would reset
        // it to zero and re-introduce the consumption-funded-by-selling artifact.
        .with_income_offset(wd.income_offset);
        *wd = rebuilt;
    }
}
