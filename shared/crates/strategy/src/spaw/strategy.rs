//! `SpawStrategy` — implements `Strategy` by composing precompute,
//! `compute_spaw_expected_run_data`, and per-turn `single_month` math
//! into the trait shape from `crates/sim/src/strategy.rs`.
//!
//! Mirrors `TpawStrategy` shape. SPAW differs from TPAW in two ways:
//! (i) stock allocation comes from `params.stock_allocation_by_mfn`,
//! not Merton's formula; (ii) spending tilt is an input (see
//! `SpawStrategy.spending_tilt_by_mfn`), not derived from RRA.
//!
//! **Vocabulary swap** (load-bearing; see `spaw/mod.rs` header):
//! `flexible` = upstream's `discretionary`, `discretionary` = upstream's
//! `general`. Cross-check tests translate at the upstream-API boundary.

use super::cashflow::SpawCashflowProjection;
use super::precompute::{
    SpawByMfn, SpawPerMonthEntry, SpawPrecomputeRunInputs, SpawPrecomputeShared,
    precompute_spaw_for_run,
};
use super::single_month::{SpawExpectedRunData, SpawRunParams, compute_spaw_expected_run_data};
use cashflow::{CashflowView, MfnWindow};
use domain::currency::{Currency, USD};
use domain::symbol::Symbol;
use domain::time::Timestamp;
use events::StrategyId;
use preference::SpendingTilt;
use sim::StrategyView;
use sim::account_routing::proportional_by_balance;
use sim::action::{Action, ActionKind, AllocationDecision, WithdrawalDecision};
use sim::portfolio_state::{AccountFold, PortfolioState};
use sim::strategy::{Strategy, StrategySeams};
use std::collections::BTreeMap;

/// SPAW strategy — selective port of upstream `bengmathew/tpaw`. Carries
/// per-month plan parameters (cashflow arrays, stock allocation schedule,
/// spending-tilt schedule) and the path anchor (`start_at`) used to map
/// per-turn `Timestamp`s to month-from-now indices.
pub struct SpawStrategy {
    pub id: StrategyId,
    pub horizon_months: usize,
    /// First turn timestamp; per-turn `act` computes
    /// `m = t.months_since(self.start_at)` for schedule indexing.
    pub start_at: Timestamp,

    pub params: SpawRunParams,
    pub shared: SpawPrecomputeShared,
    pub run_inputs: SpawPrecomputeRunInputs,

    pub income_by_mfn: Vec<f64>,
    pub essential_expenses_by_mfn: Vec<f64>,
    pub flexible_expenses_by_mfn: Vec<f64>,
    /// SPAW-specific input. TPAW derives spending tilt via Merton;
    /// SPAW takes a per-MFN schedule directly.
    pub spending_tilt_by_mfn: Vec<f32>,

    /// Cached `Symbol`s read from `MarketView::latest_return_f64` per turn.
    /// v1.0.9 perf: see `TpawStrategy.stocks_symbol` for rationale.
    stocks_symbol: Symbol,
    bonds_symbol: Symbol,

    /// Declared at construction for `CoherentStrategy::compose` compose-time
    /// checks. SpawStrategy emits `Withdrawal` + `Allocation` per turn.
    emits: Vec<ActionKind>,
}

/// Path-aware NPV recompute cache (v3.0.0 cashflow→score seam, ADR 0055).
/// SPAW analogue of TPAW's `RecomputedTail` — see `tpaw/strategy.rs` for the
/// full rationale. SPAW's backward-NPV precompute bakes in construction-time
/// income (`income_*_rate_without_current_month`), so after a mid-path income
/// change the NPV-of-future-income goes stale; this cache rebuilds the suffix
/// from the LIVE income whenever realized income at the current month diverges.
struct RecomputedTail {
    /// Per-month income the current `entries` were built from (frozen at init;
    /// the suffix is overwritten with live income on a dirty turn).
    assumed_income: Vec<f64>,
    /// Per-month essential / flexible expenses the current `entries` were built
    /// from (expenses-live, ADR 0063 — mirrors TPAW). A mid-path expense change
    /// (the disability care-expense stream, a self-funded DI premium) rebuilds
    /// the tail too. Seeded from the frozen arrays; byte-identical to them on a
    /// hazard-free path (same `facets.has(...)` projection).
    assumed_essential: Vec<f64>,
    assumed_flexible: Vec<f64>,
    /// `Some` once a recompute fires (full-length table, authoritative at
    /// indices `>= recomputed_from`); `None` on a hazard-free path → byte-
    /// identical to the frozen table.
    entries: Option<Vec<SpawPerMonthEntry>>,
    /// Lowest month index for which `entries` is authoritative.
    recomputed_from: usize,
}

/// Per-path scratch + precomputed tables consumed by `act` per turn.
pub struct SpawPathState {
    pub per_month: Vec<SpawPerMonthEntry>,
    pub expected_run: Vec<SpawExpectedRunData>,
    /// Path-aware NPV recompute cache (interior mutability; trait `PathState`
    /// stays immutable-for-the-path). See `tpaw/strategy.rs::TpawPathState` +
    /// ADR 0055.
    recomputed_tail: std::cell::RefCell<RecomputedTail>,
    /// The month's decision as `act` made it, at the month's opening (see
    /// TPAW's): the fold carries it out.
    decided: std::cell::Cell<Option<Decided>>,
}

/// What a month's decision was made from at its opening: the live (income,
/// essential, flexible) it read, and the NPV entry it decided on.
#[derive(Clone, Copy, Debug)]
struct Decided {
    month: usize,
    live: (f64, f64, f64),
    entry: SpawPerMonthEntry,
}

impl SpawStrategy {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        id: StrategyId,
        horizon_months: usize,
        start_at: Timestamp,
        params: SpawRunParams,
        shared: SpawPrecomputeShared,
        run_inputs: SpawPrecomputeRunInputs,
        income_by_mfn: Vec<f64>,
        essential_expenses_by_mfn: Vec<f64>,
        flexible_expenses_by_mfn: Vec<f64>,
        spending_tilt_by_mfn: Vec<f32>,
    ) -> Self {
        assert_eq!(income_by_mfn.len(), horizon_months);
        assert_eq!(essential_expenses_by_mfn.len(), horizon_months);
        assert_eq!(flexible_expenses_by_mfn.len(), horizon_months);
        assert_eq!(spending_tilt_by_mfn.len(), horizon_months);
        assert_eq!(params.stock_allocation_by_mfn.len(), horizon_months);
        Self {
            id,
            horizon_months,
            start_at,
            params,
            shared,
            run_inputs,
            income_by_mfn,
            essential_expenses_by_mfn,
            flexible_expenses_by_mfn,
            spending_tilt_by_mfn,
            stocks_symbol: Symbol::new("SYNTH_STOCKS"),
            bonds_symbol: Symbol::new("SYNTH_BONDS"),
            emits: vec![ActionKind::Withdrawal, ActionKind::Allocation],
        }
    }

    pub fn month_offset(&self, t: Timestamp) -> usize {
        crate::withdrawal::month_offset(self.start_at, t, self.horizon_months)
    }

    /// LIVE per-turn (net income, essential, flexible) at month `m` in ONE
    /// schedule pass (ADR 0055 income; ADR 0063 expenses-live) —
    /// bitwise-equal to the three separate single-month accessor reads by the
    /// [`CashflowView::income_essential_flex_by_mfn`] contract. Same values
    /// as the frozen `*_by_mfn[m]` slots on a hazard-free path (Pass-1
    /// parity), the in-path-updated values on a hazard path. Feeds BOTH the
    /// withdrawal decision and the `AccountFold.income` credit. Mirrors TPAW.
    fn live_triple(&self, cf: &CashflowView, m: usize) -> (f64, f64, f64) {
        let window = crate::withdrawal::single_month_window_at(self.start_at, m);
        let (mut inc, mut ess, mut flx) = ([0.0f64], [0.0f64], [0.0f64]);
        cf.income_essential_flex_by_mfn(window, &mut inc, &mut ess, &mut flx);
        (inc[0], ess[0], flx[0])
    }

    /// The per-month precompute entry for month `m`, PATH-AWARE (ADR 0055).
    /// Cheap O(1) guard (live current-month income vs the cache's assumption);
    /// on divergence, rebuild the backward-NPV scan for the suffix `[m..N)` from
    /// the live income (O(remaining)) and cache it. Returns an OWNED entry
    /// (`SpawPerMonthEntry: Copy`). Hazard-free → guard always matches →
    /// byte-identical to the frozen table. Mirrors TPAW.
    fn per_month_entry(
        &self,
        cf: &CashflowView,
        state: &SpawPathState,
        m: usize,
        // This turn's live (income, essential, flex) at `m`, already batched
        // by the caller via [`Self::live_triple`] (mirrors TPAW).
        (live_income_m, live_essential_m, live_flexible_m): (f64, f64, f64),
    ) -> SpawPerMonthEntry {
        let mut tail = state.recomputed_tail.borrow_mut();

        // Dirty? Live income OR essential OR flexible diverged at the current
        // month (expenses-live, ADR 0063 extends ADR 0055's income-only guard).
        // Normalize signed zero before the bit-compare: an empty essential/flex
        // schedule reads as -0.0 from the live accessor while the frozen array
        // seeds +0.0 (different bit patterns); `+ 0.0` collapses ±0.0 per IEEE
        // while preserving NaN, so an unchanged schedule never spuriously
        // recomputes. (Mirrors TPAW.)
        let norm = |x: f64| (x + 0.0).to_bits();
        let dirty = norm(live_income_m) != norm(tail.assumed_income[m])
            || norm(live_essential_m) != norm(tail.assumed_essential[m])
            || norm(live_flexible_m) != norm(tail.assumed_flexible[m]);
        if dirty {
            // Rebuild ALL THREE assumed suffixes over `[m..N)` from the live
            // schedule, then re-run the backward-NPV scan for `[m..N)`.
            // ONE batched schedule pass — bitwise-equal to the per-accessor
            // reads; the previous 3×(N−m) single-month calls were ~50% of
            // canonical tax-aware score CPU (profiled 2026-06-11, bead crdp;
            // mirrors TPAW).
            {
                let tail = &mut *tail;
                let window = MfnWindow {
                    start_mfn: m,
                    len: self.horizon_months - m,
                    origin: cashflow::YearMonth::from_date(self.start_at.date()),
                };
                cf.income_essential_flex_by_mfn(
                    window,
                    &mut tail.assumed_income[m..],
                    &mut tail.assumed_essential[m..],
                    &mut tail.assumed_flexible[m..],
                );
            }
            let params_by_mfn: Vec<SpawByMfn> = (0..self.horizon_months)
                .map(|j| SpawByMfn {
                    income: tail.assumed_income[j],
                    essential_expense: tail.assumed_essential[j],
                    flexible_expense: tail.assumed_flexible[j],
                    stock_allocation_savings_portfolio: self.params.stock_allocation_by_mfn[j],
                    spending_tilt: self.spending_tilt_by_mfn[j],
                })
                .collect();
            let entries = precompute_spaw_for_run(&self.shared, &self.run_inputs, &params_by_mfn);
            tail.entries = Some(entries);
            tail.recomputed_from = tail.recomputed_from.min(m);
        }

        match &tail.entries {
            Some(entries) if m >= tail.recomputed_from => entries[m],
            _ => state.per_month[m],
        }
    }
}

/// Consumes no runner-injected builder seam — explicit no-op opt-in
/// (ADR 0111): SPAW has no tax-aware anchor, no separate spending
/// horizon, and a goal-blind withdrawal — injections are correctly ignored.
impl StrategySeams for SpawStrategy {}

impl Strategy for SpawStrategy {
    type PathState = SpawPathState;

    fn id(&self) -> StrategyId {
        self.id.clone()
    }

    fn init_path<V: StrategyView>(&self, view: &V, _seed: u64) -> Self::PathState {
        // Build per-month plan-params snapshot from strategy config.
        let params_by_mfn: Vec<SpawByMfn> = (0..self.horizon_months)
            .map(|m| SpawByMfn {
                income: self.income_by_mfn[m],
                essential_expense: self.essential_expenses_by_mfn[m],
                flexible_expense: self.flexible_expenses_by_mfn[m],
                stock_allocation_savings_portfolio: self.params.stock_allocation_by_mfn[m],
                spending_tilt: self.spending_tilt_by_mfn[m],
            })
            .collect();

        // Backward-NPV scan with fixed allocation + input spending-tilt schedule.
        let per_month = precompute_spaw_for_run(&self.shared, &self.run_inputs, &params_by_mfn);

        // Live-state read: PortfolioState supplies the starting balance.
        let initial_balance = view.portfolio().balance_f64();

        // Expected-returns pass: produces per-month wealth_minus_npv_essential
        // consumed by normal runs for scaling.
        let expected_run = compute_spaw_expected_run_data(
            &self.params,
            initial_balance,
            &self.income_by_mfn,
            &self.essential_expenses_by_mfn,
            &self.flexible_expenses_by_mfn,
            self.run_inputs.expected_monthly_stocks,
            self.run_inputs.expected_monthly_bonds,
            &per_month,
        );

        SpawPathState {
            per_month,
            expected_run,
            recomputed_tail: std::cell::RefCell::new(RecomputedTail {
                assumed_income: self.income_by_mfn.clone(),
                assumed_essential: self.essential_expenses_by_mfn.clone(),
                assumed_flexible: self.flexible_expenses_by_mfn.clone(),
                entries: None,
                recomputed_from: self.horizon_months,
            }),
            decided: std::cell::Cell::new(None),
        }
    }

    fn act<V: StrategyView>(
        &self,
        view: &V,
        state: &Self::PathState,
        t: Timestamp,
        _seed: u64,
    ) -> Vec<Action> {
        use super::single_month::single_month_with_rate_recovery;

        let m = self.month_offset(t);

        let portfolio = view.portfolio();
        let balance = portfolio.balance_f64();

        // The month's returns are applied in the fold, after the decision.
        // Only the month's ending balance depends on them, and `act` emits
        // none of it, so it reads no return.
        let (returns_stocks, returns_bonds) = (0.0, 0.0);

        // v3.0.0: LIVE income AND LIVE expenses (shared accessors) + path-aware
        // NPV entry (ADR 0055 income; ADR 0063 expenses-live). A mid-path expense
        // shock is funded from the portfolio, mirroring TPAW.
        // Build the per-turn cashflow view ONCE and reuse it across every live
        // read this turn (income + essential + flex + the per_month_entry guard);
        // collapses the ~6 `view.cashflow()` calls/turn (each paying a per-month-
        // series clone) to one. Byte-identical — a pure projection of the same
        // `&self`. Mirrors TPAW. See merrillfront-j515.2.
        let cf = view.cashflow();
        // ONE batched read of (income, essential, flex) at `m` feeds the
        // withdrawal decision AND the per_month_entry guard (see live_triple).
        let (live_income, live_essential, live_flexible) = self.live_triple(&cf, m);
        let entry =
            self.per_month_entry(&cf, state, m, (live_income, live_essential, live_flexible));
        state.decided.set(Some(Decided {
            month: m,
            live: (live_income, live_essential, live_flexible),
            entry,
        }));
        let outcome = single_month_with_rate_recovery(
            m,
            balance,
            &self.params,
            live_income,
            live_essential,
            live_flexible,
            returns_stocks,
            returns_bonds,
            &entry,
            false,
            Some(&state.expected_run[m]),
        );
        let mr = outcome.month_result;

        // from_f64_retain preserves f64 precision through the Decimal
        // boundary; from_f64 (default FromPrimitive) truncates and breaks
        // byte-identity. Failure → 0 is the safety net only.
        let to_usd = Currency::<USD>::from_f64_retain;

        let essential = to_usd(mr.withdrawals_essential);
        let flexible = to_usd(mr.withdrawals_flexible);
        let discretionary = to_usd(mr.withdrawals_discretionary);

        // Per-account attribution via the default routing rule for the
        // v2.0.0 migration window: split the total proportionally to each
        // account's current balance. Asset-location-aware sequencing is
        // v2.0.0 tax-optimize. For canonical single-account households,
        // 100% routes to the one account (proportional reduces to identity).
        let total = essential + flexible + discretionary;
        let attribution = proportional_by_balance(portfolio.state(), total);

        vec![
            Action::Withdrawal(
                WithdrawalDecision::new(essential, flexible, discretionary, attribution)
                    // SPAW shares the floor/ceiling clamp, so it too surfaces the
                    // PRE-clamp discretionary (uvzl.11).
                    .with_prescribed_discretionary(to_usd(mr.prescribed_discretionary)),
            ),
            Action::Allocation(AllocationDecision {
                stock_fraction: mr.after_withdrawals_allocation_savings_portfolio,
                per_account: BTreeMap::new(),
            }),
        ]
    }

    fn fold_portfolio<V: StrategyView>(
        &self,
        prior: PortfolioState,
        state: &Self::PathState,
        actions: &[Action],
        view: &V,
        t: Timestamp,
    ) -> PortfolioState {
        use super::single_month::single_month_with_rate_recovery;

        let m = self.month_offset(t);

        // Wealth dynamics are recomputed from f64-pure inputs (prior balance,
        // market returns, per-month plan) — NOT by recovering withdrawal
        // amounts from the Decimal-wrapped Actions. The f64→Decimal→f64
        // boundary is lossy at the ULP level; byte-identity vs upstream's
        // pure-f64 run_spaw_normal requires we keep wealth math on f64.
        // Actions remain the auditable trail (Decimal); the live state
        // computes alongside.
        //
        // We still read `stock_fraction` from the Allocation action because
        // f32-in-AllocationDecision is native (no Decimal roundtrip).
        //
        // Performance: this runs single_month_with_rate_recovery a second
        // time per turn (act called it once). The architecturally clean fix
        // would reshape Strategy::act → (Vec<Action>, PathTransition); SPAW
        // mirrors TPAW's punt here. See
        // docs/architecture/notes/2026-05-12-fold-portfolio-generalization-constraints.md
        // for the constraint set the eventual reshape ADR must satisfy.
        let empty_per_account: BTreeMap<domain::id::AccountId, f32> = BTreeMap::new();
        // ADR 0043: stock_fraction is emergent; this fallback only fires on a missing Allocation action (strategies always emit one).
        let (stock_fraction, per_account_stock_fraction) = actions
            .iter()
            .find_map(|a| match a {
                Action::Allocation(d) => Some((d.stock_fraction, &d.per_account)),
                _ => None,
            })
            .unwrap_or_else(|| (prior.aggregate_stock_fraction(), &empty_per_account));

        let market = view.market();
        let returns_stocks = market
            .latest_return_f64(&self.stocks_symbol)
            .expect("fold_portfolio requires SYNTH_STOCKS return at turn t")
            as f32;
        let returns_bonds = market
            .latest_return_f64(&self.bonds_symbol)
            .expect("fold_portfolio requires SYNTH_BONDS return at turn t")
            as f32;

        // The month was decided at its opening (`act`): the fold carries out
        // that decision, from what `act` read, never deciding again from what
        // the month's events changed since; it credits the pay the month
        // brought (the shared live read, ADR 0055), as TPAW's fold does.
        let cf = view.cashflow();
        let (live_income, _, _) = self.live_triple(&cf, m);
        let Decided {
            live: (decided_income, decided_essential, decided_flexible),
            entry,
            ..
        } = state
            .decided
            .get()
            .filter(|d| d.month == m)
            .expect("a month is folded only after it is decided");
        let mut outcome = single_month_with_rate_recovery(
            m,
            prior.total_balance(),
            &self.params,
            decided_income,
            decided_essential,
            decided_flexible,
            returns_stocks,
            returns_bonds,
            &entry,
            false,
            Some(&state.expected_run[m]),
        );
        if decided_income != live_income {
            // The month brought other pay than it was decided on: the decided
            // spending and allocation, on the pay that came.
            let mr = &mut outcome.month_result;
            let acw = crate::withdrawal::common::apply_contributions_and_withdrawals(
                prior.total_balance(),
                live_income,
                crate::withdrawal::common::TargetWithdrawals {
                    essential: mr.withdrawals_essential,
                    flexible: mr.withdrawals_flexible,
                    discretionary: mr.withdrawals_discretionary,
                },
            );
            outcome.balance_ending = crate::withdrawal::common::apply_allocation(
                mr.after_withdrawals_allocation_savings_portfolio,
                returns_stocks,
                returns_bonds,
                acw.balance,
                entry.npv_approx.income_bond_rate_without_current_month,
            )
            .balance;
            mr.withdrawals_total = acw.withdrawals.total;
        }

        // Per-account writes (merrillfront-1p9), mirroring TPAW.
        // `outcome.balance_ending` is the monolithic f64-pure aggregate
        // (not per-account decomposable), so the single-account case (every
        // golden) absorbs it verbatim and the recomputed cache stays
        // byte-identical; multi-account distributes per account. See
        // `PortfolioState::fold_accounts`.
        let empty_attribution = BTreeMap::new();
        let attribution = actions
            .iter()
            .find_map(|a| match a {
                Action::Withdrawal(wd) => Some(&wd.per_account_attribution),
                _ => None,
            })
            .unwrap_or(&empty_attribution);

        let mut next = prior;
        next.fold_accounts(AccountFold {
            at: t.date(),
            aggregate_ending_balance: outcome.balance_ending,
            stock_fraction,
            per_account_stock_fraction,
            returns_a: returns_stocks as f64,
            returns_b: returns_bonds as f64,
            withdrawal_total: outcome.month_result.withdrawals_total,
            attribution,
            // Single shared live read — income lands EXACTLY ONCE (the single-
            // account path already absorbed it via `aggregate_ending_balance`).
            // See ADR 0055.
            income: live_income,
        });
        next
    }

    fn emits(&self) -> &[ActionKind] {
        &self.emits
    }
}

/// SPAW configuration — strategy-specific knobs not in `PreferenceSnapshot`.
/// γ and floor are read from `view.preference()`. `stock_allocation_by_mfn`
/// and `spending_tilt_by_mfn` are SPAW-specific, not user preferences.
#[derive(Debug, Clone)]
pub struct SpawConfig {
    pub id: StrategyId,
    pub horizon_months: usize,
    pub start_at: Timestamp,
    pub shared: SpawPrecomputeShared,
    pub run_inputs: SpawPrecomputeRunInputs,
    pub withdrawal_start_month: usize,
    /// SPAW-specific: per-month stock allocation schedule.
    pub stock_allocation_by_mfn: Vec<f32>,
    /// SPAW-specific: per-month spending-tilt schedule.
    pub spending_tilt_by_mfn: Vec<f32>,
    /// Default if `view.preference().discretionary_spending_ceiling()` is `None`.
    pub default_spending_ceiling: Option<Currency<USD>>,
    /// Default additive spending-tilt override if missing from the view.
    /// SPAW reads but doesn't currently consume the tilt in its core
    /// math (which uses an externally-supplied
    /// `spending_tilt_by_mfn` schedule); the read is for symmetry with
    /// TPAW and for future-where-SPAW-might-route-it. Typically
    /// `SpendingTilt(0.0)`.
    pub default_additional_spending_tilt: SpendingTilt,
}

/// Errors returned by `SpawStrategy::from_view` when required user
/// preferences are missing.
#[derive(Debug, thiserror::Error, PartialEq)]
pub enum SpawError {
    #[error("γ (risk aversion) not set in PreferenceView; required for SPAW")]
    MissingGamma,
}

impl SpawStrategy {
    /// Build a SPAW strategy by reading cashflow + preferences from the
    /// supplied view. Mirrors `TpawStrategy::from_view`. Note SPAW does
    /// not consume γ in its core math directly (RRA isn't an input to
    /// `SpawRunParams`), but γ must still be set on the household: the
    /// strategy is meant for an actual planning context where the user
    /// has expressed risk aversion.
    pub fn from_view<V: StrategyView>(
        config: SpawConfig,
        view: &V,
        window: MfnWindow,
    ) -> Result<Self, SpawError> {
        let prefs = view.preference();
        let _gamma = prefs.gamma().ok_or(SpawError::MissingGamma)?;
        let floor = prefs.discretionary_spending_floor();
        let ceiling = prefs
            .discretionary_spending_ceiling()
            .or(config.default_spending_ceiling);

        let _tilt = prefs
            .additional_spending_tilt()
            .unwrap_or(config.default_additional_spending_tilt);

        let shared = config.shared;

        let cashflow = SpawCashflowProjection::from_view(&view.cashflow(), window);

        let to_f64 = |c: Currency<USD>| c.to_f64_lossy();
        let params = SpawRunParams {
            withdrawal_start_month: config.withdrawal_start_month,
            discretionary_spending_ceiling: ceiling.map(to_f64),
            discretionary_spending_floor: floor.map(to_f64),
            stock_allocation_by_mfn: config.stock_allocation_by_mfn,
        };

        Ok(Self::new(
            config.id,
            config.horizon_months,
            config.start_at,
            params,
            shared,
            config.run_inputs,
            cashflow.income_by_mfn,
            cashflow.essential_expenses_by_mfn,
            // Vocab swap: projection's `discretionary` → strategy's `flexible`.
            cashflow.discretionary_expenses_by_mfn,
            config.spending_tilt_by_mfn,
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::time::Date;
    use events::EventLog;
    use rust_decimal::Decimal;
    use sim::view::SimView;

    fn fixture_strategy(horizon_months: usize) -> SpawStrategy {
        let stock_alloc = 0.6_f32;
        SpawStrategy::new(
            StrategyId("spaw-test".into()),
            horizon_months,
            Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap()),
            SpawRunParams {
                withdrawal_start_month: 0,
                discretionary_spending_ceiling: None,
                discretionary_spending_floor: None,
                stock_allocation_by_mfn: vec![stock_alloc; horizon_months],
            },
            SpawPrecomputeShared { legacy_target: 0.0 },
            SpawPrecomputeRunInputs {
                expected_monthly_stocks: 1.05_f32.powf(1.0 / 12.0) - 1.0,
                expected_monthly_bonds: 1.02_f32.powf(1.0 / 12.0) - 1.0,
            },
            vec![0.0_f64; horizon_months],
            vec![0.0_f64; horizon_months],
            vec![0.0_f64; horizon_months],
            vec![0.0_f32; horizon_months],
        )
    }

    #[test]
    fn init_path_constructs_valid_state() {
        let s = fixture_strategy(12);
        let log = EventLog::in_memory();
        let p = PortfolioState::new(100_000.0, 0.6);
        let m = market::MarketState::empty();
        let c = cashflow::CashflowState::empty();
        let pr = preference::PreferenceSnapshot::default();
        let h = sim::HouseholdSnapshot::empty();
        let tax = sim::TaxState::default();
        let hz = domain::time::TimeRange::new(domain::time::Timestamp::now(), 0);
        let view = SimView::new(&log, &p, &m, &c, &pr, &h, &tax, &hz);
        let state = s.init_path(&view, 42);
        assert_eq!(state.per_month.len(), 12);
        assert_eq!(state.expected_run.len(), 12);
    }

    #[test]
    fn init_path_deterministic() {
        let s = fixture_strategy(6);
        let log = EventLog::in_memory();
        let p = PortfolioState::new(100_000.0, 0.6);
        let m = market::MarketState::empty();
        let c = cashflow::CashflowState::empty();
        let pr = preference::PreferenceSnapshot::default();
        let h = sim::HouseholdSnapshot::empty();
        let tax = sim::TaxState::default();
        let hz = domain::time::TimeRange::new(domain::time::Timestamp::now(), 0);
        let view = SimView::new(&log, &p, &m, &c, &pr, &h, &tax, &hz);
        let a = s.init_path(&view, 42);
        let b = s.init_path(&view, 42);
        assert_eq!(a.per_month.len(), b.per_month.len());
        for (m, (pa, pb)) in a.per_month.iter().zip(b.per_month.iter()).enumerate() {
            assert_eq!(
                pa.cumulative_1_plus_g_over_1_plus_r, pb.cumulative_1_plus_g_over_1_plus_r,
                "cumulative diverged at m={m}"
            );
        }
    }

    #[test]
    fn emits_declares_withdrawal_and_allocation_kinds() {
        let s = fixture_strategy(12);
        let emits = s.emits();
        assert!(emits.contains(&ActionKind::Withdrawal));
        assert!(emits.contains(&ActionKind::Allocation));
        assert_eq!(emits.len(), 2);
    }

    #[test]
    fn id_round_trips() {
        let s = fixture_strategy(12);
        assert_eq!(s.id(), StrategyId("spaw-test".into()));
    }

    #[test]
    fn month_offset_computes_from_start() {
        let s = fixture_strategy(12);
        let t0 = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let t6 = Timestamp::from_date(Date::from_ymd(2026, 7, 1).unwrap());
        assert_eq!(s.month_offset(t0), 0);
        assert_eq!(s.month_offset(t6), 6);
    }

    fn fixture_config(horizon: usize) -> SpawConfig {
        SpawConfig {
            id: StrategyId("spaw-from-view".into()),
            horizon_months: horizon,
            start_at: Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap()),
            shared: SpawPrecomputeShared { legacy_target: 0.0 },
            run_inputs: SpawPrecomputeRunInputs {
                expected_monthly_stocks: 1.05_f32.powf(1.0 / 12.0) - 1.0,
                expected_monthly_bonds: 1.02_f32.powf(1.0 / 12.0) - 1.0,
            },
            withdrawal_start_month: 0,
            stock_allocation_by_mfn: vec![0.6_f32; horizon],
            spending_tilt_by_mfn: vec![0.0_f32; horizon],
            default_spending_ceiling: None,
            default_additional_spending_tilt: SpendingTilt(0.0),
        }
    }

    #[test]
    fn from_view_missing_gamma_returns_error() {
        let log = EventLog::in_memory();
        let p = PortfolioState::default();
        let m = market::MarketState::empty();
        let c = cashflow::CashflowState::empty();
        let pr = preference::PreferenceSnapshot::default();
        let h = sim::HouseholdSnapshot::empty();
        let tax = sim::TaxState::default();
        let hz = domain::time::TimeRange::new(domain::time::Timestamp::now(), 0);
        let view = SimView::new(&log, &p, &m, &c, &pr, &h, &tax, &hz);
        let window =
            cashflow::MfnWindow::from_origin(cashflow::YearMonth::new(2026, 1).unwrap(), 12);
        let result = SpawStrategy::from_view(fixture_config(12), &view, window);
        assert_eq!(result.err(), Some(SpawError::MissingGamma));
    }

    #[test]
    fn from_view_builds_strategy_when_required_prefs_present() {
        use preference::{Gamma, PreferenceSnapshot};

        let log = EventLog::in_memory();
        let p = PortfolioState::default();
        let m = market::MarketState::empty();
        let c = cashflow::CashflowState::empty();
        let pr = PreferenceSnapshot {
            gamma: Some(Gamma(2.5)),
            discretionary_spending_floor: Some(Currency::<USD>::new(Decimal::new(100_000, 2))),
            ..PreferenceSnapshot::default()
        };
        let h = sim::HouseholdSnapshot::empty();
        let tax = sim::TaxState::default();
        let hz = domain::time::TimeRange::new(domain::time::Timestamp::now(), 0);
        let view = SimView::new(&log, &p, &m, &c, &pr, &h, &tax, &hz);
        let window =
            cashflow::MfnWindow::from_origin(cashflow::YearMonth::new(2026, 1).unwrap(), 12);
        let s = SpawStrategy::from_view(fixture_config(12), &view, window).unwrap();
        assert_eq!(s.horizon_months, 12);
        assert_eq!(s.params.discretionary_spending_floor, Some(1000.0));
        assert_eq!(s.params.stock_allocation_by_mfn.len(), 12);
    }

    // ---- SPAW-intrinsic invariants (Layer 2 of 1d.10) ----
    //
    // These exercise SPAW's structural guarantees by driving the per-turn
    // function directly (rather than going through MCRunner's full
    // Action-emission pipeline). The per-turn fn is what `act` calls
    // internally; identity of the allocation/tilt fields holds at that
    // boundary.

    use super::super::precompute::precompute_spaw_for_run;
    use super::super::single_month::single_month_with_rate_recovery;

    /// Build a strategy with non-trivial cashflow + returns to exercise
    /// every code path in `single_month_with_rate_recovery`, but with a
    /// FLAT allocation schedule (so the invariant has a precise target).
    fn invariant_strategy(horizon: usize, stock_alloc: f32) -> SpawStrategy {
        SpawStrategy::new(
            StrategyId("spaw-invariant".into()),
            horizon,
            Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap()),
            SpawRunParams {
                withdrawal_start_month: 6,
                discretionary_spending_ceiling: None,
                discretionary_spending_floor: None,
                stock_allocation_by_mfn: vec![stock_alloc; horizon],
            },
            SpawPrecomputeShared {
                legacy_target: 10_000.0,
            },
            SpawPrecomputeRunInputs {
                expected_monthly_stocks: 1.05_f32.powf(1.0 / 12.0) - 1.0,
                expected_monthly_bonds: 1.02_f32.powf(1.0 / 12.0) - 1.0,
            },
            vec![1000.0_f64; horizon],
            vec![500.0_f64; horizon],
            vec![200.0_f64; horizon],
            vec![0.0_f32; horizon],
        )
    }

    /// Drive the strategy's per-turn fn forward with a deterministic
    /// returns sequence, threading balance through. Returns the per-month
    /// MonthResults so invariants can be asserted over them.
    fn drive_per_turn(
        s: &SpawStrategy,
        state: &SpawPathState,
        initial_balance: f64,
        returns_fn: impl Fn(usize) -> (f32, f32),
    ) -> Vec<crate::withdrawal::result::MonthResult> {
        let mut balance = initial_balance;
        let mut out = Vec::with_capacity(s.horizon_months);
        for m in 0..s.horizon_months {
            let (rs, rb) = returns_fn(m);
            let outcome = single_month_with_rate_recovery(
                m,
                balance,
                &s.params,
                s.income_by_mfn[m],
                s.essential_expenses_by_mfn[m],
                s.flexible_expenses_by_mfn[m],
                rs,
                rb,
                &state.per_month[m],
                false,
                Some(&state.expected_run[m]),
            );
            out.push(outcome.month_result);
            balance = outcome.balance_ending;
        }
        out
    }

    /// Build the path state by invoking the same machinery init_path does,
    /// without needing a SimView (we provide initial_balance directly).
    fn build_state(s: &SpawStrategy, initial_balance: f64) -> SpawPathState {
        let params_by_mfn: Vec<super::super::precompute::SpawByMfn> = (0..s.horizon_months)
            .map(|m| super::super::precompute::SpawByMfn {
                income: s.income_by_mfn[m],
                essential_expense: s.essential_expenses_by_mfn[m],
                flexible_expense: s.flexible_expenses_by_mfn[m],
                stock_allocation_savings_portfolio: s.params.stock_allocation_by_mfn[m],
                spending_tilt: s.spending_tilt_by_mfn[m],
            })
            .collect();
        let per_month = precompute_spaw_for_run(&s.shared, &s.run_inputs, &params_by_mfn);
        let expected_run = super::super::single_month::compute_spaw_expected_run_data(
            &s.params,
            initial_balance,
            &s.income_by_mfn,
            &s.essential_expenses_by_mfn,
            &s.flexible_expenses_by_mfn,
            s.run_inputs.expected_monthly_stocks,
            s.run_inputs.expected_monthly_bonds,
            &per_month,
        );
        SpawPathState {
            per_month,
            expected_run,
            recomputed_tail: std::cell::RefCell::new(RecomputedTail {
                assumed_income: s.income_by_mfn.clone(),
                assumed_essential: s.essential_expenses_by_mfn.clone(),
                assumed_flexible: s.flexible_expenses_by_mfn.clone(),
                entries: None,
                recomputed_from: s.horizon_months,
            }),
            decided: std::cell::Cell::new(None),
        }
    }

    /// SPAW with a flat `stock_allocation_by_mfn` must emit a flat
    /// `after_withdrawals_allocation_savings_portfolio` (the strategy's
    /// allocation is a pure look-up — no path-dependence on returns).
    #[test]
    fn constant_allocation_invariant() {
        let horizon = 24;
        let expected_alloc = 0.6_f32;
        let s = invariant_strategy(horizon, expected_alloc);
        let state = build_state(&s, 200_000.0);

        // Deterministic non-trivial returns sequence.
        let months = drive_per_turn(&s, &state, 200_000.0, |m| {
            (0.005 + (m as f32) * 0.0002, 0.001)
        });

        for (m, r) in months.iter().enumerate() {
            assert_eq!(
                r.after_withdrawals_allocation_savings_portfolio.to_bits(),
                expected_alloc.to_bits(),
                "alloc diverged at m={m}: got {} expected {}",
                r.after_withdrawals_allocation_savings_portfolio,
                expected_alloc,
            );
        }
    }

    /// Every emitted MonthResult.spending_tilt is bit-equal 0.0. SPAW
    /// writes 0.0 by design (the tilt is baked into the precompute
    /// schedule, not emitted on the MonthResult).
    #[test]
    fn spending_tilt_zero_invariant() {
        let horizon = 24;
        let s = invariant_strategy(horizon, 0.6);
        let state = build_state(&s, 200_000.0);

        let months = drive_per_turn(&s, &state, 200_000.0, |m| {
            (0.005 + (m as f32) * 0.0002, 0.001)
        });

        for (m, r) in months.iter().enumerate() {
            assert_eq!(
                r.spending_tilt.to_bits(),
                0.0_f32.to_bits(),
                "spending_tilt nonzero at m={m}: {}",
                r.spending_tilt,
            );
        }
    }

    /// SPAW's per-MFN allocation is a function of `params.stock_allocation_by_mfn`,
    /// not of realized returns. Two drives of the same strategy with
    /// different return sequences must emit the same per-MFN
    /// `after_withdrawals_allocation_savings_portfolio` sequence.
    #[test]
    fn allocation_mfn_path_independence() {
        let horizon = 24;
        let s = invariant_strategy(horizon, 0.6);
        let state = build_state(&s, 200_000.0);

        // Two distinct deterministic return sequences.
        let returns_a = |m: usize| (0.005 + (m as f32) * 0.0002, 0.001);
        let returns_b = |m: usize| (-0.003 + (m as f32) * 0.0005, 0.0008);

        let months_a = drive_per_turn(&s, &state, 200_000.0, returns_a);
        let months_b = drive_per_turn(&s, &state, 200_000.0, returns_b);

        for (m, (a, b)) in months_a.iter().zip(months_b.iter()).enumerate() {
            assert_eq!(
                a.after_withdrawals_allocation_savings_portfolio.to_bits(),
                b.after_withdrawals_allocation_savings_portfolio.to_bits(),
                "alloc diverged across return seqs at m={m}: a={} b={}",
                a.after_withdrawals_allocation_savings_portfolio,
                b.after_withdrawals_allocation_savings_portfolio,
            );
        }
    }
}
