//! `TpawStrategy` — implements `Strategy` by composing precompute,
//! expected-returns pass, and per-turn `single_month` math into the trait
//! shape from `crates/sim/src/strategy.rs`.
//!
//! Phase 1d.6 wires `act` and `fold_portfolio` against `PortfolioView`
//! live state. `init_path` reads the initial balance from
//! `view.portfolio().balance_f64()`. Per turn, `act` reads the live
//! balance and emits `Withdrawal + Allocation` Actions, none of which
//! depends on the month's returns; `fold_portfolio` applies
//! contributions+withdrawals then allocation+returns to step the live
//! `PortfolioState` forward.
//!
//! **Vocabulary swap** (load-bearing; see `tpaw/mod.rs` header):
//! `flexible` = upstream's `discretionary`, `discretionary` = upstream's
//! `general`. Cross-check tests translate at the upstream-API boundary.

use super::cashflow::TpawCashflowProjection;
use super::precompute::{
    TpawByMfn, TpawPerMonthEntry, TpawPrecomputeRunInputs, TpawPrecomputeShared,
    precompute_tpaw_for_run_with_horizon_pinned,
};
use super::single_month::{
    FundingRule, TpawExpectedRunData, TpawExpectedRunOutput, TpawRunParams,
    compute_tpaw_expected_run_data_with_savings_allocation,
};
use cashflow::{CashflowView, MfnWindow};
use domain::currency::{Currency, USD};
use domain::symbol::Symbol;
use domain::time::Timestamp;
use events::StrategyId;
use preference::{SpendingTilt, TimePreference};
use sim::StrategyView;
use sim::account_routing::proportional_by_balance;
use sim::action::{Action, ActionKind, AllocationDecision, WithdrawalDecision};
use sim::portfolio_state::{AccountFold, PortfolioState};
use sim::strategy::{Strategy, StrategySeams};
use std::collections::BTreeMap;

/// TPAW strategy — selective port of upstream `bengmathew/tpaw`. Carries
/// per-month plan parameters (cashflow arrays, γ-by-MFN), scalar Merton
/// inputs, and the path anchor (`start_at`) used to map per-turn
/// `Timestamp`s to month-from-now indices.
pub struct TpawStrategy {
    pub id: StrategyId,
    pub horizon_months: usize,
    /// First turn timestamp; the per-turn `act` computes
    /// `m = t.months_since(self.start_at)` to index into the per-MFN
    /// schedules and `state.per_month[m]` / `state.expected_run[m]`.
    pub start_at: Timestamp,

    pub params: TpawRunParams,
    /// Share Plan’s surplus-retention policy; defaults off for existing trials.
    pub planned_spending: bool,
    pub shared: TpawPrecomputeShared,
    pub run_inputs: TpawPrecomputeRunInputs,

    pub income_by_mfn: Vec<f64>,
    pub essential_expenses_by_mfn: Vec<f64>,
    pub flexible_expenses_by_mfn: Vec<f64>,
    pub consumption_gamma_by_mfn: Vec<f32>,

    /// Per-month expected investment tax (USD), netted into the
    /// expected-wealth anchor so the flex-scale dial compares realized
    /// post-tax wealth against a *post-tax* expectation (ADR 0080). The
    /// strategy stays tax-naive — this series is computed by the runner
    /// (the per-year settlement debits on the MC, averaged; path-independent)
    /// and injected. `None` ⇒ the anchor is the legacy tax-free trajectory,
    /// byte-identical to pre-0080 (frictionless evaluation never sets it).
    pub expected_investment_tax_by_mfn: Option<Vec<f64>>,

    /// Spending-amortization horizon in months (ADR 0081 Decision 1). When
    /// `Some(h)`, the general/discretionary bucket is amortized over the first
    /// `h` months (the household's realistic spending horizon = expected
    /// lifespan, supplied by the runner) instead of the full sim horizon, so the
    /// no-bequest household stops planning its surplus spend-down to age 111.
    /// The income/essential/legacy NPVs keep the full horizon (longevity-safe
    /// floor). `None` ⇒ the full schedule, byte-identical to pre-0081.
    pub planning_horizon_months: Option<usize>,

    /// Fixed-weight allocation pin (the flat-optimum study's fixed-W arms,
    /// docs/studies/2026-07-12-flat-optimum-tpaw-vs-fixed-9010.md, spec D1).
    /// `Some(w)` ⇒ every precompute pass prices the portfolio at stock
    /// fraction `w` instead of the per-month Merton share, keeping the
    /// spending budget consistent with a constant-W portfolio. The emitted
    /// Allocation action is NOT changed here — the `TpawSpendFixedAlloc`
    /// wrapper owns the emission override. `None` ⇒ byte-identical to
    /// canonical TPAW.
    pub pinned_stock_allocation: Option<f32>,

    /// ADR 0091 (goal-set monotonicity): the flexible demand schedule split into
    /// **priority tranches**, senior-first — `flexible_demand_by_priority[p][m]`
    /// is goal-of-rank-`p`'s flexible demand (USD) at month `m`, over the full
    /// horizon. The runner fills this from the plan's goals (one tranche per
    /// goal in priority order, plus a final catch-all tranche for any flexible
    /// flow bound to no goal) so the tranches sum to `flexible_expenses_by_mfn`.
    /// When `Some` and the funding rule is `Goals`, the per-month flexible
    /// draw fills the affordable budget across tranches in priority order
    /// (`get_target_withdrawals`), so deleting a junior goal cannot starve a
    /// senior one. `None` (the default, and every `Dial` plan) ⇒ goal-blind,
    /// byte-identical to the pre-0091 dial.
    pub flexible_demand_by_priority: Option<Vec<Vec<f64>>>,

    /// Cached `Symbol`s read from `MarketView::latest_return_f64` per turn.
    /// v1.0.9 perf: prior to caching, `act` and `fold_portfolio` allocated
    /// a `Symbol` (String inside) per call — 4 allocations per turn per
    /// path. Hardcoded to match `BlockBootstrapSampler`'s
    /// `"SYNTH_STOCKS"` / `"SYNTH_BONDS"` symbols.
    stocks_symbol: Symbol,
    bonds_symbol: Symbol,

    /// Action kinds this strategy emits (declared for
    /// `CoherentStrategy::compose` compose-time checks in Phase 1d.7+).
    /// TpawStrategy emits `Withdrawal` + `Allocation`, one of each per
    /// turn.
    emits: Vec<ActionKind>,
}

/// Path-aware NPV recompute cache (v3.0.0 cashflow→score seam, ADR 0055).
///
/// TPAW's backward-NPV precompute bakes in construction-time income
/// (`income_without_current_month`), so after a mid-path income change a fixed
/// current-month income still leaves the NPV-OF-FUTURE-income stale. This cache
/// holds a recomputed per-month tail rebuilt from the LIVE income whenever the
/// realized income at the current month diverges from what the cache assumed.
///
/// Detection is mechanism-agnostic: we watch the realized net income (not the
/// event variant), so a stopped salary, a started EI/CPP-D stream, a modify, or
/// an income-relevant death are ALL caught — whatever changed the schedule. The
/// guard is O(1) per turn (one current-month read vs the assumed value); the
/// suffix rebuild is O(remaining) and fires only on the turn income changed.
struct RecomputedTail {
    /// Per-month income the current `entries` were built from. Initialized to
    /// the frozen construction-time `income_by_mfn`; on a dirty turn at month
    /// `m`, the suffix `[m..N)` is overwritten with the live income and
    /// `entries` is rebuilt for `[m..N)`.
    assumed_income: Vec<f64>,
    /// Per-month essential / flexible expenses the current `entries` were built
    /// from (expenses-live, ADR 0063). Mirror `assumed_income` for the expense
    /// side: a mid-path essential/flex change — the disability care-expense
    /// stream, a self-funded DI premium — rebuilds the tail too, so the
    /// withdrawal decision and realized wealth fund the realized need rather
    /// than the construction-time target. Seeded from the frozen
    /// `essential_expenses_by_mfn` / `flexible_expenses_by_mfn`; byte-identical
    /// to them on a hazard-free path (same `facets.has(...)` projection), so the
    /// dirty guard never fires and the strategy goldens are untouched.
    assumed_essential: Vec<f64>,
    assumed_flexible: Vec<f64>,
    /// `Some` once a recompute has fired: a full-length per-month table whose
    /// entries at index `>= recomputed_from` are the path-aware values. Indices
    /// `< recomputed_from` are unused (those turns already passed). `None` until
    /// the first income change, so a hazard-free path recomputes NOTHING and
    /// stays byte-identical to the frozen table.
    entries: Option<Vec<TpawPerMonthEntry>>,
    /// Lowest month index for which `entries` is authoritative.
    recomputed_from: usize,
}

/// Per-path scratch + precomputed tables consumed by `act` per turn.
pub struct TpawPathState {
    /// Per-month NPV scan + Merton allocation, computed once per path from the
    /// construction-time (frozen) income. Authoritative on a hazard-free path.
    pub per_month: Vec<TpawPerMonthEntry>,
    /// Per-month wealth + elasticity data from the expected-returns pass,
    /// used by normal runs to scale flexible/legacy spending.
    pub expected_run: Vec<TpawExpectedRunData>,
    /// NPV of legacy goal at month 0 — exposed for the planner UI's
    /// "today view" (Phase 5+ consumer).
    pub legacy_npv_month_0: f64,
    /// Path-aware NPV recompute cache (interior mutability). The `Strategy`
    /// trait keeps `PathState` immutable-for-the-path (`act`/`fold_portfolio`
    /// take `&PathState`); the recomputed tail is TPAW-LOCAL state behind a
    /// `RefCell`, so we react to in-path income changes WITHOUT reshaping the
    /// trait to `&mut PathState` (deferred to a separate ADR — it would ripple
    /// to every strategy + the runner's borrow scoping). See ADR 0055.
    recomputed_tail: std::cell::RefCell<RecomputedTail>,
    /// ADR 0091: per-month per-priority flex tranches, `flex_priority[m][p] =
    /// (demand_this_month, remaining_flex_pv)` for goal-of-rank-`p`, built once
    /// in `init_path` from [`TpawStrategy::flexible_demand_by_priority`] using
    /// the frozen per-month portfolio discount. `None` ⇒ goal-blind (the default
    /// and every `Dial` path), byte-identical to pre-0091.
    flex_priority: Option<Vec<Vec<(f64, f64)>>>,
    /// ADR 0092: `fw_by_tranche[m][k]` = the EXPECTED financial wealth at month
    /// `m`'s start of the baseline spending essentials + flex goals
    /// senior-or-equal to tranche `k` (the senior-cohort baseline; the
    /// denominator of the per-priority dial scale). Built once in `init_path`
    /// alongside `expected_run`. `None` ⇒ the ADR 0091 single-scale path (no
    /// per-priority goals / `Dial` / no-goal), byte-identical.
    fw_by_tranche: Option<Vec<Vec<f64>>>,
    /// ADR 0092: per-path REALIZED senior-cohort shadow balances — the numerator
    /// of the per-priority dial scale. `shadow_realized[k]` is a parallel
    /// portfolio spending essentials + the senior cohort of tranche `k` (the same
    /// junior-free spending as `fw_by_tranche[*][k]`) advanced with the path's
    /// REALIZED returns. Comparing it to the expected cohort baseline makes the
    /// dial measure pure market surprise — junior-independent in BOTH terms, so a
    /// senior goal's funding cannot be dragged by a junior goal's spend (the
    /// realized-balance half of the 2nd channel). Length `K-1` (the most-junior
    /// tranche's cohort IS the main path, so it falls back to the realized
    /// balance). Advanced once per month in `fold_portfolio`; `shadow_month`
    /// guards the once-per-month advance against the act/fold double-call.
    /// `None` ⇒ no per-priority goals (byte-identical).
    shadow_realized: Option<std::cell::RefCell<Vec<f64>>>,
    /// ADR 0092: the next month index `shadow_realized` should be advanced for
    /// (start-of-month cursor; see `shadow_realized`).
    shadow_month: std::cell::Cell<usize>,
    /// The month's decision as `act` made it, at the month's opening. The
    /// fold carries it out; it never decides again from what the month's
    /// events changed (a death, a disability, an income event).
    decided: std::cell::Cell<Option<Decided>>,
}

/// What a month's decision was made from at its opening: the live (income,
/// essential, flexible) it read, and the NPV entry it decided on.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Decided {
    pub(crate) month: usize,
    pub(crate) live: (f64, f64, f64),
    pub(crate) entry: TpawPerMonthEntry,
}

impl Decided {
    /// The decision made for month `m`; a fold without one is a runner bug.
    pub(crate) fn of(cell: &std::cell::Cell<Option<Decided>>, m: usize) -> Decided {
        cell.get()
            .filter(|d| d.month == m)
            .expect("a month is folded only after it is decided")
    }
}

/// ADR 0091: turn the priority-split flex demand schedule into per-month tranches
/// `out[m][p] = (demand_p[m], remaining_flex_pv_p[m])`, senior-first. The
/// remaining PV is the backward NPV recurrence over months `> m`, discounted at
/// the **same per-month portfolio rate** the precompute used for the aggregate
/// `flexible_expenses_without_current_month` (reconstructed from each entry's
/// `stock_allocation_total_portfolio` + the run's expected returns), so the
/// tranche PVs sum to the aggregate flex PV the affordability budget is measured
/// against. Path-independent (expected-return discount, fixed schedule).
fn build_flex_priority_tranches(
    demand_by_priority: &[Vec<f64>],
    per_month: &[TpawPerMonthEntry],
    run_inputs: &TpawPrecomputeRunInputs,
) -> Vec<Vec<(f64, f64)>> {
    let n = per_month.len();
    let premium = run_inputs.expected_monthly_stocks - run_inputs.expected_monthly_bonds;
    let mut out: Vec<Vec<(f64, f64)>> = vec![Vec::with_capacity(demand_by_priority.len()); n];
    for demand in demand_by_priority {
        debug_assert_eq!(demand.len(), n);
        let mut pv_with = 0.0_f64;
        // Backward recurrence: pv_with = pv_with * discount + demand[m];
        // remaining (months > m) = pv_with - demand[m]. Mirrors precompute.rs.
        let mut remaining = vec![0.0_f64; n];
        for m in (0..n).rev() {
            let one_plus_r = 1.0_f32
                + premium * per_month[m].stock_allocation_total_portfolio
                + run_inputs.expected_monthly_bonds;
            let discount = (1.0_f32 / one_plus_r) as f64;
            pv_with = pv_with * discount + demand[m];
            remaining[m] = pv_with - demand[m];
        }
        for m in 0..n {
            out[m].push((demand[m], remaining[m]));
        }
    }
    out
}

impl TpawStrategy {
    /// Construct from per-month plan arrays + scalar inputs. All `_by_mfn`
    /// slices must have length `horizon_months`.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        id: StrategyId,
        horizon_months: usize,
        start_at: Timestamp,
        params: TpawRunParams,
        shared: TpawPrecomputeShared,
        run_inputs: TpawPrecomputeRunInputs,
        income_by_mfn: Vec<f64>,
        essential_expenses_by_mfn: Vec<f64>,
        flexible_expenses_by_mfn: Vec<f64>,
        consumption_gamma_by_mfn: Vec<f32>,
    ) -> Self {
        assert_eq!(income_by_mfn.len(), horizon_months);
        assert_eq!(essential_expenses_by_mfn.len(), horizon_months);
        assert_eq!(flexible_expenses_by_mfn.len(), horizon_months);
        assert_eq!(consumption_gamma_by_mfn.len(), horizon_months);
        Self {
            id,
            horizon_months,
            start_at,
            params,
            planned_spending: false,
            shared,
            run_inputs,
            income_by_mfn,
            essential_expenses_by_mfn,
            flexible_expenses_by_mfn,
            consumption_gamma_by_mfn,
            expected_investment_tax_by_mfn: None,
            planning_horizon_months: None,
            pinned_stock_allocation: None,
            flexible_demand_by_priority: None,
            stocks_symbol: Symbol::new("SYNTH_STOCKS"),
            bonds_symbol: Symbol::new("SYNTH_BONDS"),
            emits: vec![ActionKind::Withdrawal, ActionKind::Allocation],
        }
    }

    /// Use the same scheduled-spending ceiling as the interactive Plan.
    pub fn with_planned_spending(mut self) -> Self {
        self.planned_spending = true;
        self
    }

    /// Set the dial's funding rule (ADR 0085). `Dial` (the default) is the
    /// canonical wealth-relative dial; `Goals` drives the dial from risky
    /// financial surplus only. No registered strategy uses `Goals` since the
    /// `tpawg` family was retired.
    pub fn with_funding_rule(mut self, funding_rule: FundingRule) -> Self {
        self.params.funding_rule = funding_rule;
        self
    }

    /// Pin precompute portfolio rates and savings returns to stock allocation
    /// `w`. Actual withdrawals, expected wealth, and priority-goal shadow
    /// portfolios use the same allocation. Consumed by `TpawSpendFixedAlloc`.
    pub fn with_pinned_stock_allocation(mut self, w: f32) -> Self {
        assert!((0.0..=1.0).contains(&w), "pinned allocation out of [0,1]");
        self.pinned_stock_allocation = Some(w);
        self
    }

    /// Month offset from `start_at` to `t`. Used to look up per-MFN
    /// schedules (income, expenses, γ) at the right index. Asserts the
    /// offset is < `horizon_months`.
    pub fn month_offset(&self, t: Timestamp) -> usize {
        crate::withdrawal::month_offset(self.start_at, t, self.horizon_months)
    }

    /// LIVE per-turn (net income, essential, flexible) at month `m` in ONE
    /// schedule pass — the v3.0.0 cashflow→score seam (ADR 0055 income;
    /// ADR 0063 expenses-live). Bitwise-equal to reading
    /// `CashflowView::{net_income_at_mfn, essential_per_month, flex_per_month}`
    /// separately over the single-month window at `m` (the
    /// [`CashflowView::income_essential_flex_by_mfn`] contract): on a
    /// hazard-free path each equals its frozen `*_by_mfn[m]` slot (Pass-1
    /// parity); on a hazard path each reflects the in-path change (stopped
    /// salary / started EI / CPP-D; a disability care expense / DI premium).
    /// These are the ONE set of reads both the withdrawal decision
    /// (`single_month`) and the realized-wealth credit/draw
    /// (`AccountFold.income`, the essential funding) flow from, so a
    /// sampler-emitted change reaches BOTH the decision and the ledger.
    /// `act` / `fold_portfolio` each need the triple (decision + the
    /// `per_month_entry` guard), so one batched read replaces six
    /// single-month accessor calls per turn.
    fn live_triple(&self, cf: &CashflowView, m: usize) -> (f64, f64, f64) {
        let window = crate::withdrawal::single_month_window_at(self.start_at, m);
        let (mut inc, mut ess, mut flx) = ([0.0f64], [0.0f64], [0.0f64]);
        cf.income_essential_flex_by_mfn(window, &mut inc, &mut ess, &mut flx);
        (inc[0], ess[0], flx[0])
    }

    /// The per-month precompute entry for month `m`, PATH-AWARE (ADR 0055).
    ///
    /// Cheap guard: compare this turn's live income at `m` to the value the
    /// recompute cache assumed for `m`. If they match, no income event has
    /// landed that affects `m` — return the cached recomputed entry (if a prior
    /// recompute covers `m`) or the frozen construction-time entry. If they
    /// differ, an income change folded this turn: rebuild the backward-NPV scan
    /// for the suffix `[m..N)` from the live income (O(remaining), backward +
    /// independent per run, so a suffix recompute is correct), cache it, and
    /// return the fresh entry. Returns an OWNED entry (`TpawPerMonthEntry: Copy`)
    /// so no borrow escapes the `RefCell` guard.
    ///
    /// On a hazard-free path the guard always matches → `entries` stays `None`
    /// → byte-identical to the frozen table (the strategy goldens).
    fn per_month_entry(
        &self,
        cf: &CashflowView,
        state: &TpawPathState,
        m: usize,
        // This turn's live (income, essential, flex) at `m` — the caller
        // (`act` / `fold_portfolio`) already batched the read via
        // [`Self::live_triple`]; threading it here avoids re-reading the
        // same month for the guard.
        (live_income_m, live_essential_m, live_flexible_m): (f64, f64, f64),
    ) -> TpawPerMonthEntry {
        let mut tail = state.recomputed_tail.borrow_mut();

        // Dirty? Live income OR essential OR flexible at the current month
        // diverged from the cache's assumption (expenses-live, ADR 0063 extends
        // the income-only guard of ADR 0055). Bit-compare so an exact-equal f64
        // is not a recompute — keeps the hazard-free path byte-identical — but
        // FIRST normalize signed zero: an empty essential/flex schedule reads as
        // -0.0 from the live accessor while the frozen array seeds +0.0, and the
        // two have different bit patterns. `+ 0.0` collapses ±0.0 per IEEE while
        // preserving NaN (NaN-safe, unlike `==`), so a genuinely unchanged
        // schedule never spuriously recomputes.
        let norm = |x: f64| (x + 0.0).to_bits();
        let dirty = norm(live_income_m) != norm(tail.assumed_income[m])
            || norm(live_essential_m) != norm(tail.assumed_essential[m])
            || norm(live_flexible_m) != norm(tail.assumed_flexible[m]);
        if dirty {
            // Rebuild ALL THREE assumed suffixes over `[m..N)` from the live
            // schedule, then re-run the backward NPV scan for `[m..N)`. (A
            // disability turn changes income AND the care expense together, so
            // this is the same set of turns the income-only guard already fired
            // on — no new recompute turns.)
            //
            // ONE batched schedule pass (bitwise-equal to the per-accessor
            // reads — see `income_essential_flex_by_mfn`): on an FX-moving CAD
            // household this rebuild fires every turn (the live CAD flows
            // reprice at the per-turn rate), and the previous 3×(N−m)
            // single-month accessor calls were ~50% of canonical tax-aware
            // score CPU (profiled 2026-06-11, bead crdp).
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
            let params_by_mfn: Vec<TpawByMfn> = (0..self.horizon_months)
                .map(|j| TpawByMfn {
                    income: tail.assumed_income[j],
                    essential_expense: tail.assumed_essential[j],
                    flexible_expense: tail.assumed_flexible[j],
                    consumption_gamma: self.consumption_gamma_by_mfn[j],
                })
                .collect();
            // The backward scan is O(N) and independent per run; recomputing the
            // whole array (then reading the suffix) keeps the recurrence's
            // num_months/exponent terms exact. The work is bounded by N and fires
            // only on income-change turns, so amortized cost stays O(remaining)
            // across the path (each change recomputes once).
            let entries = precompute_tpaw_for_run_with_horizon_pinned(
                &self.shared,
                &self.run_inputs,
                &params_by_mfn,
                self.planning_horizon_months,
                self.pinned_stock_allocation,
            );
            tail.entries = Some(entries);
            tail.recomputed_from = tail.recomputed_from.min(m);
        }

        match &tail.entries {
            // A recompute has fired and covers `m` → use the path-aware entry.
            Some(entries) if m >= tail.recomputed_from => entries[m],
            // No recompute yet (hazard-free), or `m` precedes the recompute
            // window (can't happen — turns are monotone) → frozen entry.
            _ => state.per_month[m],
        }
    }
}

/// Runner-injected builder seams (ADR 0111: bodies moved verbatim from the
/// `Strategy` impl when the seams split into `StrategySeams`; no ported math
/// touched — these are merrillfront input adaptations, ADR 0080/0081/0091).
impl StrategySeams for TpawStrategy {
    /// ADR 0080: store the per-month expected investment-tax series so
    /// `init_path` builds a *post-tax* expected-wealth anchor. `by_mfn.len()`
    /// must equal `horizon_months`.
    fn with_expected_investment_tax(mut self, by_mfn: Vec<f64>) -> Self {
        assert_eq!(by_mfn.len(), self.horizon_months);
        self.expected_investment_tax_by_mfn = Some(by_mfn);
        self
    }

    fn uses_tax_aware_anchor(&self) -> bool {
        true
    }

    /// ADR 0081 D1: amortize the general/discretionary bucket over `months`
    /// (the household's realistic spending horizon) rather than the full sim
    /// horizon. Decoupled from the sim's forced-death horizon, which still
    /// bounds path truncation and the income/essential NPVs.
    fn with_spending_planning_horizon(mut self, months: usize) -> Self {
        self.planning_horizon_months = Some(months);
        self
    }

    /// ADR 0091: store the senior-first priority-tranche flex demand schedule
    /// (each inner `Vec` length `horizon_months`). `init_path` turns it into the
    /// per-month per-priority `(demand, remaining_pv)` tranches the `Goals`
    /// flexible draw fills in priority order. Empty input ⇒ goal-blind.
    fn with_flex_priority(mut self, demand_by_priority: Vec<Vec<f64>>) -> Self {
        if demand_by_priority.is_empty() {
            self.flexible_demand_by_priority = None;
            return self;
        }
        for tranche in &demand_by_priority {
            assert_eq!(
                tranche.len(),
                self.horizon_months,
                "flex priority tranche length must equal horizon_months"
            );
        }
        self.flexible_demand_by_priority = Some(demand_by_priority);
        self
    }
}

impl Strategy for TpawStrategy {
    type PathState = TpawPathState;

    fn id(&self) -> StrategyId {
        self.id.clone()
    }

    fn init_path<V: StrategyView>(&self, view: &V, _seed: u64) -> Self::PathState {
        // Build per-month plan-params snapshot from strategy config.
        let params_by_mfn: Vec<TpawByMfn> = (0..self.horizon_months)
            .map(|m| TpawByMfn {
                income: self.income_by_mfn[m],
                essential_expense: self.essential_expenses_by_mfn[m],
                flexible_expense: self.flexible_expenses_by_mfn[m],
                consumption_gamma: self.consumption_gamma_by_mfn[m],
            })
            .collect();

        // Backward-NPV scan + per-month Merton. ADR 0081 D1: the general-bucket
        // amortization spans the spending-planning horizon (expected lifespan),
        // decoupled from the full sim horizon used by the NPV accumulations.
        let per_month = precompute_tpaw_for_run_with_horizon_pinned(
            &self.shared,
            &self.run_inputs,
            &params_by_mfn,
            self.planning_horizon_months,
            self.pinned_stock_allocation,
        );

        // ADR 0091: build the per-month per-priority flex tranches once, from
        // the priority-split demand schedule + the frozen per-month portfolio
        // discount. Path-independent (no realized balance), so it is correct for
        // both the expected and normal runs; income-hazard recompute is not
        // reflected here, which only matters on hazard paths (none in the
        // goal-set-monotonicity comparison) and is a second-order approximation
        // of the affordability frontier. `None` ⇒ goal-blind (byte-identical).
        let flex_priority = self
            .flexible_demand_by_priority
            .as_ref()
            .map(|by_pri| build_flex_priority_tranches(by_pri, &per_month, &self.run_inputs));

        // Live-state read: PortfolioState supplies the starting balance.
        let initial_balance = view.portfolio().balance_f64();

        // Expected-returns pass: produces per-month elasticity data
        // consumed by normal runs.
        let TpawExpectedRunOutput {
            expected_data: expected_run,
            fw_by_tranche,
        } = compute_tpaw_expected_run_data_with_savings_allocation(
            &self.params,
            initial_balance,
            &self.income_by_mfn,
            &self.essential_expenses_by_mfn,
            &self.flexible_expenses_by_mfn,
            self.run_inputs.expected_monthly_stocks,
            self.run_inputs.expected_monthly_bonds,
            &per_month,
            self.expected_investment_tax_by_mfn.as_deref(),
            flex_priority.as_deref(),
            self.pinned_stock_allocation,
        );

        let legacy_npv_month_0 = per_month[0].npv_approx.legacy_exact;

        TpawPathState {
            per_month,
            expected_run,
            legacy_npv_month_0,
            recomputed_tail: std::cell::RefCell::new(RecomputedTail {
                assumed_income: self.income_by_mfn.clone(),
                assumed_essential: self.essential_expenses_by_mfn.clone(),
                assumed_flexible: self.flexible_expenses_by_mfn.clone(),
                entries: None,
                recomputed_from: self.horizon_months,
            }),
            flex_priority,
            // ADR 0092: seed each senior-cohort shadow at the starting balance
            // (= the expected baseline's month-0 value), so month 0's scale is
            // exactly 1 (no surprise yet) and matches the expected anchor. One
            // entry per senior cohort (`K-1`); the most-junior tranche uses the
            // main realized balance via the `get` fallback.
            shadow_realized: fw_by_tranche.as_ref().map(|fw| {
                let n_senior = fw
                    .first()
                    .map(|row| row.len().saturating_sub(1))
                    .unwrap_or(0);
                std::cell::RefCell::new(vec![initial_balance; n_senior])
            }),
            shadow_month: std::cell::Cell::new(0),
            fw_by_tranche,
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
        use super::single_month::single_month_with_savings_allocation;

        let m = self.month_offset(t);

        let portfolio = view.portfolio();
        let balance = portfolio.balance_f64();

        // The month's returns are applied in the fold, after the decision.
        // Only the month's ending balance depends on them, and `act` emits
        // none of it, so it reads no return.
        let (returns_stocks, returns_bonds) = (0.0, 0.0);

        // v3.0.0: LIVE income AND LIVE expenses (shared accessors) feed the
        // withdrawal decision (ADR 0055 income; ADR 0063 expenses-live extends it
        // to essential/flex). A mid-path expense shock (a disability care cost, a
        // self-funded DI premium) is now FUNDED from the portfolio — the
        // essential withdrawal rises to meet the realized need rather than the
        // construction-time target. `per_month_entry` returns the path-aware
        // NPV tail when income OR an expense changed mid-path, else the frozen
        // construction-time entry (byte-identical on a hazard-free path).
        // Build the per-turn cashflow view ONCE and reuse it across every live
        // read this turn (income + essential + flex + the per_month_entry guard).
        // `CashflowView::cashflow()` pays a per-month-series clone per call, so
        // collapsing the ~6 calls/turn to one is a per-turn allocation cut on the
        // hot path; the reads are byte-identical (the view is a pure projection of
        // the same `&self`). See merrillfront-j515.2.
        let cf = view.cashflow();
        // ONE batched read of (income, essential, flex) at `m` feeds the
        // withdrawal decision AND the per_month_entry guard — bitwise-equal
        // to the previous six single-month accessor calls (see live_triple).
        let (live_income, live_essential, live_flexible) = self.live_triple(&cf, m);
        let entry =
            self.per_month_entry(&cf, state, m, (live_income, live_essential, live_flexible));
        state.decided.set(Some(Decided {
            month: m,
            live: (live_income, live_essential, live_flexible),
            entry,
        }));
        // ADR 0092: the per-path realized senior-cohort shadow balances (numerator
        // of the per-priority dial). The Ref guard lives across the call.
        let shadow_ref = state.shadow_realized.as_ref().map(|c| c.borrow());
        let shadow_slice = shadow_ref.as_deref().map(|v| v.as_slice());
        let outcome = super::spending_policy::spending_decision(
            self.planned_spending,
            live_flexible,
            &self.params,
            |params| {
                single_month_with_savings_allocation(
                    m,
                    balance,
                    params,
                    live_income,
                    live_essential,
                    live_flexible,
                    returns_stocks,
                    returns_bonds,
                    &entry,
                    false,
                    Some(&state.expected_run[m]),
                    state.flex_priority.as_ref().map(|f| f[m].as_slice()),
                    state.fw_by_tranche.as_ref().map(|f| f[m].as_slice()),
                    shadow_slice,
                    self.pinned_stock_allocation,
                )
            },
        );
        drop(shadow_ref);
        let mr = outcome.month_result;

        // `from_f64_retain` is the lossless f64-precision-preserving
        // constructor; `from_f64` (default `FromPrimitive`) truncates at
        // ~15 sigfigs and breaks byte-identity at the upstream cross-check
        // boundary. Failure (NaN/Inf) → 0 is the safety net only.
        let to_usd = Currency::<USD>::from_f64_retain;

        let essential = to_usd(mr.withdrawals_essential);
        let flexible = to_usd(mr.withdrawals_flexible);
        let discretionary = to_usd(mr.withdrawals_discretionary);

        // Per-account attribution via the default routing rule for the
        // v2.0.0 multi-account migration window: split the total
        // proportionally to each account's current balance. Asset-location-
        // aware sequencing is v2.0.0 tax-optimize. For canonical single-
        // account households, 100% routes to the one account (proportional
        // reduces to identity).
        let total = essential + flexible + discretionary;
        let attribution = proportional_by_balance(portfolio.state(), total);

        vec![
            Action::Withdrawal(
                WithdrawalDecision::new(essential, flexible, discretionary, attribution)
                    // Surface the PRE-clamp discretionary (uvzl.11): when the
                    // ceiling binds, this exceeds `discretionary` above; the gap
                    // is the sustainable-spend capacity the upside axis reads.
                    .with_prescribed_discretionary(to_usd(mr.prescribed_discretionary))
                    // rtc6sq: income funds consumption before any portfolio sale.
                    // The realization layer nets this offset so the appreciated
                    // taxable lot is only sold for the shortfall — never to fund
                    // spending the paycheck already covered. `live_income` is the
                    // same per-turn income the wealth fold credits (handles
                    // mid-path income changes), so the offset stays consistent
                    // with the balance.
                    .with_income_offset(to_usd(live_income.max(0.0))),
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
        use super::single_month::single_month_with_savings_allocation;

        let m = self.month_offset(t);

        // Wealth dynamics are recomputed from f64-pure inputs (prior
        // balance, market returns, per-month plan) — NOT by recovering
        // withdrawal amounts from the Decimal-wrapped Actions. The
        // f64→Decimal→f64 boundary is lossy at the ULP level
        // (`from_f64_retain` + `to_f64` is not a bit-exact round-trip),
        // and byte-identity vs upstream's pure-f64 run_tpaw_normal
        // requires we keep wealth math on the f64 path. Actions remain
        // the auditable trail (Decimal); the live state computes
        // alongside.
        //
        // We still read `stock_fraction` from the Allocation action
        // because f32-in-AllocationDecision is native (no Decimal
        // roundtrip), so it's lossless.
        //
        // Performance: this runs `single_month_with_savings_allocation` a
        // second time per turn (`act`, above, already called it once).
        // If that 2x cost ever matters in a profile, the architecturally
        // clean fix is to reshape `Strategy::act` to return both
        // `Vec<Action>` AND a `PathTransition` struct
        // (balance_ending, stock_fraction), so `fold_portfolio` consumes
        // the precomputed transition rather than re-running the math.
        // Strategy trait shape change; not warranted for v1.0.0
        // (TPAW runs are fast enough that the duplication doesn't show
        // up).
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
        // that decision, from what `act` read (the live income, essential and
        // flexible spending, and the path-aware NPV entry), never deciding
        // again from what the month's events changed since (a death, a
        // disability, an income event). The pay the month actually brought
        // (the shared live read, ADR 0055) is what it credits: on a month
        // without such an event the two are the same read.
        let cf = view.cashflow();
        let (live_income, _, _) = self.live_triple(&cf, m);
        let Decided {
            live: (decided_income, decided_essential, decided_flexible),
            entry,
            ..
        } = Decided::of(&state.decided, m);
        // ADR 0092: read the realized senior-cohort shadow balances (numerator)
        // for THIS month's decision, then advance them for next month below.
        let shadow_ref = state.shadow_realized.as_ref().map(|c| c.borrow());
        let shadow_slice = shadow_ref.as_deref().map(|v| v.as_slice());
        let mut outcome = super::spending_policy::spending_decision(
            self.planned_spending,
            decided_flexible,
            &self.params,
            |params| {
                single_month_with_savings_allocation(
                    m,
                    prior.total_balance(),
                    params,
                    decided_income,
                    decided_essential,
                    decided_flexible,
                    returns_stocks,
                    returns_bonds,
                    &entry,
                    false,
                    Some(&state.expected_run[m]),
                    state.flex_priority.as_ref().map(|f| f[m].as_slice()),
                    state.fw_by_tranche.as_ref().map(|f| f[m].as_slice()),
                    shadow_slice,
                    self.pinned_stock_allocation,
                )
            },
        );
        drop(shadow_ref);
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
                entry.npv_approx.income_without_current_month,
            )
            .balance;
            mr.withdrawals_total = acw.withdrawals.total;
        }

        // ADR 0092: advance the realized senior-cohort shadow balances by one
        // month, using the path's REALIZED returns but the FROZEN spending plan +
        // precompute (the realized twin of the `fw_by_tranche` expected baseline —
        // same junior-free cohort spending, only the returns differ, so the dial
        // ratio is pure market surprise). Guarded by `shadow_month` so the
        // act+fold double-call advances exactly once per month.
        if let (Some(cell), Some(fp)) =
            (state.shadow_realized.as_ref(), state.flex_priority.as_ref())
        {
            if state.shadow_month.get() == m {
                let mut shadow = cell.borrow_mut();
                for (k, bal) in shadow.iter_mut().enumerate() {
                    let oc = single_month_with_savings_allocation(
                        m,
                        *bal,
                        &self.params,
                        self.income_by_mfn[m],
                        self.essential_expenses_by_mfn[m],
                        self.flexible_expenses_by_mfn[m],
                        returns_stocks,
                        returns_bonds,
                        &state.per_month[m],
                        true,
                        None,
                        Some(&fp[m][0..=k]),
                        None,
                        None,
                        self.pinned_stock_allocation,
                    );
                    *bal = oc.balance_ending;
                    if let Some(tax) = self.expected_investment_tax_by_mfn.as_ref() {
                        *bal = (*bal - tax[m]).max(0.0);
                    }
                }
                state.shadow_month.set(m + 1);
            }
        }

        // Per-account writes (merrillfront-1p9). `outcome.balance_ending` is
        // the monolithic aggregate from the f64-pure `single_month` path
        // (NPV-of-income, ceiling/floor, rate-recovery — not per-account
        // decomposable), so the single-account case (every golden) absorbs
        // it verbatim and the recomputed cache stays byte-identical.
        // Multi-account distributes returns / withdrawal / income per
        // account; see `PortfolioState::fold_accounts`.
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
            // Single shared live read — NOT the frozen array. Drives the
            // multi-account income credit; the single-account path already
            // absorbed income via `aggregate_ending_balance` (so income lands
            // EXACTLY ONCE — no double-count). See ADR 0055.
            income: live_income,
        });
        next
    }

    fn emits(&self) -> &[ActionKind] {
        &self.emits
    }
}

/// TPAW configuration — strategy-specific knobs that aren't user-stated
/// preferences. γ and floor are read from `view.preference()` and not in
/// this struct.
///
/// Per Phase 2a design D3: optional user preferences (`discretionary_spending_ceiling`,
/// `time_preference`, `additional_spending_tilt`) get defaults here; if
/// they appear in `view.preference()`, those win. Required preferences
/// (γ, floor) error loudly at strategy construction if missing from the
/// view.
#[derive(Debug, Clone)]
pub struct TpawConfig {
    pub id: StrategyId,
    pub horizon_months: usize,
    pub start_at: Timestamp,
    pub shared: TpawPrecomputeShared,
    pub run_inputs: TpawPrecomputeRunInputs,
    pub withdrawal_start_month: usize,
    /// Default spending ceiling if `view.preference().discretionary_spending_ceiling()`
    /// is `None`. Typically `None` (no ceiling).
    pub default_spending_ceiling: Option<Currency<USD>>,
    /// Default time preference (Merton ρ) if missing from the view.
    /// Routed into `shared.time_preference` at `from_view` time.
    /// Typically `TimePreference(0.0)`.
    pub default_time_preference: TimePreference,
    /// Default additive spending-tilt override if missing from the view.
    /// Routed into `shared.annual_additional_spending_tilt` at
    /// `from_view` time. Typically `SpendingTilt(0.0)`.
    pub default_additional_spending_tilt: SpendingTilt,
}

/// Errors returned by `TpawStrategy::from_view` when required user
/// preferences are missing from the view.
#[derive(Debug, thiserror::Error, PartialEq)]
pub enum TpawError {
    #[error("γ (risk aversion) not set in PreferenceView; required for TPAW")]
    MissingGamma,
}

impl TpawStrategy {
    /// Build a TPAW strategy by reading cashflow + preferences from the
    /// supplied view. Per Phase 2a design D3 + D4: required preferences
    /// (γ, floor) must be present in `view.preference()`; optional
    /// preferences (ceiling, bequest, tilt) fall back to `config`
    /// defaults. Cashflow comes from `view.cashflow()` over `window`.
    ///
    /// **Vocabulary swap** (see `tpaw/mod.rs`): the projection's
    /// `discretionary_expenses_by_mfn` maps to the strategy's
    /// `flexible_expenses_by_mfn` (upstream's `discretionary` = our
    /// `flexible`).
    pub fn from_view<V: StrategyView>(
        config: TpawConfig,
        view: &V,
        window: MfnWindow,
    ) -> Result<Self, TpawError> {
        let prefs = view.preference();
        let gamma = prefs.gamma().ok_or(TpawError::MissingGamma)?;
        let floor = prefs.discretionary_spending_floor();
        let ceiling = prefs
            .discretionary_spending_ceiling()
            .or(config.default_spending_ceiling);

        // Route time_preference + additional_spending_tilt into shared.
        // `shared` was previously hardcoded by callers (typically 0.0);
        // a real preference value, when set, now drives Merton's tilt.
        let time_preference = prefs
            .time_preference()
            .unwrap_or(config.default_time_preference);
        let additional_spending_tilt = prefs
            .additional_spending_tilt()
            .unwrap_or(config.default_additional_spending_tilt);
        let cashflow = TpawCashflowProjection::from_view(&view.cashflow(), window);

        // Map preference scalars into per-MFN arrays.
        let consumption_gamma = gamma.0 as f32;
        let consumption_gamma_by_mfn = vec![consumption_gamma; config.horizon_months];

        let mut shared = config.shared;
        shared.time_preference = time_preference.0 as f32;
        shared.annual_additional_spending_tilt = additional_spending_tilt.0 as f32;
        // Pin bequest γ to consumption γ in v1.0. Bequest scoring is
        // deferred to v1.1; the two-γ split earns its keep only when
        // bequest is measured. See docs/plans/2026-05-13-phase-4-design.md.
        shared.bequest_gamma = consumption_gamma;

        let to_f64 = |c: Currency<USD>| c.to_f64_lossy();
        let params = TpawRunParams {
            withdrawal_start_month: config.withdrawal_start_month,
            discretionary_spending_ceiling: ceiling.map(to_f64),
            discretionary_spending_floor: floor.map(to_f64),
            // Canonical TPAW dial by default; `with_funding_rule` can
            // flip this to `Goals` (ADR 0085).
            funding_rule: FundingRule::default(),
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
            consumption_gamma_by_mfn,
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

    fn fixture_strategy(horizon_months: usize) -> TpawStrategy {
        let consumption_gamma = 2.0_f32;
        TpawStrategy::new(
            StrategyId("tpaw-test".into()),
            horizon_months,
            Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap()),
            TpawRunParams {
                withdrawal_start_month: 0,
                discretionary_spending_ceiling: None,
                discretionary_spending_floor: None,
                funding_rule: Default::default(),
            },
            TpawPrecomputeShared {
                annual_empirical_log_variance_stocks: 0.04,
                time_preference: 0.0,
                annual_additional_spending_tilt: 0.0,
                bequest_gamma: 4.0,
                legacy_target: 0.0,
            },
            TpawPrecomputeRunInputs {
                expected_monthly_stocks: 1.05_f32.powf(1.0 / 12.0) - 1.0,
                expected_monthly_bonds: 1.02_f32.powf(1.0 / 12.0) - 1.0,
                expected_annual_stocks: 0.05,
                expected_annual_bonds: 0.02,
            },
            vec![0.0_f64; horizon_months],
            vec![0.0_f64; horizon_months],
            vec![0.0_f64; horizon_months],
            vec![consumption_gamma; horizon_months],
        )
    }

    /// Build a TPAW strategy with a binding discretionary ceiling: zero
    /// planned expenses + a large portfolio mean the NPV-prescribed
    /// discretionary is large, but the low ceiling clamps the *realized*
    /// discretionary down. The emitted `WithdrawalDecision` must surface the
    /// PRE-clamp value in `prescribed_discretionary` (uvzl.11 / Design §5.2).
    fn fixture_strategy_with_ceiling(horizon_months: usize, ceiling: f64) -> TpawStrategy {
        let consumption_gamma = 2.0_f32;
        TpawStrategy::new(
            StrategyId("tpaw-ceiling-test".into()),
            horizon_months,
            Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap()),
            TpawRunParams {
                withdrawal_start_month: 0,
                discretionary_spending_ceiling: Some(ceiling),
                discretionary_spending_floor: None,
                funding_rule: Default::default(),
            },
            TpawPrecomputeShared {
                annual_empirical_log_variance_stocks: 0.04,
                time_preference: 0.0,
                annual_additional_spending_tilt: 0.0,
                bequest_gamma: 4.0,
                legacy_target: 0.0,
            },
            TpawPrecomputeRunInputs {
                expected_monthly_stocks: 1.05_f32.powf(1.0 / 12.0) - 1.0,
                expected_monthly_bonds: 1.02_f32.powf(1.0 / 12.0) - 1.0,
                expected_annual_stocks: 0.05,
                expected_annual_bonds: 0.02,
            },
            vec![0.0_f64; horizon_months],
            vec![0.0_f64; horizon_months],
            vec![0.0_f64; horizon_months],
            vec![consumption_gamma; horizon_months],
        )
    }

    /// Seed a `MarketState` with flat (0%) SYNTH_STOCKS + SYNTH_BONDS returns
    /// at `at` — enough for `TpawStrategy::act` to read `latest_return_f64`.
    fn market_with_flat_returns(at: Timestamp) -> market::MarketState {
        use domain::id::EventId;
        use domain::rate::ReturnRate;
        use events::{Actor, SamplerId, SystemActor};
        let mut log = EventLog::in_memory();
        for sym in ["SYNTH_STOCKS", "SYNTH_BONDS"] {
            let payload = market::events::MarketEvent::ReturnsObserved {
                symbol: Symbol::new(sym),
                return_: ReturnRate::new(Decimal::ZERO),
            };
            let env = market::codec::encode(
                &payload,
                EventId::new(),
                at,
                at,
                Actor::System(SystemActor::Sampler(SamplerId("test".into()))),
            );
            log.append(env).unwrap();
        }
        market::MarketState::from_log(&log)
    }

    #[test]
    fn planned_spending_keeps_surplus_in_both_actions_and_native_fold() {
        let horizon = 120;
        let start = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let s = fixture_strategy_with_ceiling(horizon, 1_000.0).with_planned_spending();
        let market = market_with_flat_returns(start);
        let log = EventLog::in_memory();
        let p = PortfolioState::new(500_000.0, 0.6);
        let c = cashflow::CashflowState::empty();
        let pr = preference::PreferenceSnapshot::default();
        let h = sim::HouseholdSnapshot::empty();
        let tax = sim::TaxState::default();
        let hz = domain::time::TimeRange::new(start, horizon as u32);
        let view = SimView::new(&log, &p, &market, &c, &pr, &h, &tax, &hz);
        let state = s.init_path(&view, 42);
        let actions = s.act(&view, &state, start, 42);
        let w = actions
            .iter()
            .find_map(|a| match a {
                Action::Withdrawal(w) => Some(w),
                _ => None,
            })
            .unwrap();
        assert_eq!(w.discretionary.to_f64_lossy(), 0.0);
        let after = s.fold_portfolio(p.clone(), &state, &actions, &view, start);
        assert!((after.total_balance() - 500_000.0).abs() < 1e-6);
    }

    #[test]
    fn withdrawal_emits_prescribed_discretionary_pre_clamp() {
        let horizon = 12;
        let start = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let s = fixture_strategy_with_ceiling(horizon, 1_000.0);

        let market = market_with_flat_returns(start);
        let log = EventLog::in_memory();
        let p = PortfolioState::new(5_000_000.0, 0.6);
        let c = cashflow::CashflowState::empty();
        let pr = preference::PreferenceSnapshot::default();
        let h = sim::HouseholdSnapshot::empty();
        let tax = sim::TaxState::default();
        let hz = domain::time::TimeRange::new(start, horizon as u32);
        let view = SimView::new(&log, &p, &market, &c, &pr, &h, &tax, &hz);

        let state = s.init_path(&view, 42);
        let actions = s.act(&view, &state, start, 42);

        let wd = actions
            .iter()
            .find_map(|a| match a {
                Action::Withdrawal(w) => Some(w),
                _ => None,
            })
            .expect("TPAW emits a Withdrawal action");

        // Pre-clamp prescribed >= realized (clamped) discretionary.
        assert!(
            wd.prescribed_discretionary >= wd.discretionary,
            "pre-clamp prescribed ({:?}) must be >= realized discretionary ({:?})",
            wd.prescribed_discretionary,
            wd.discretionary
        );
        // Positive: the large portfolio funds a real prescribed discretionary.
        assert!(
            wd.prescribed_discretionary > Currency::<USD>::zero(),
            "prescribed discretionary must be > 0 when wealth funds it"
        );
        // The ceiling genuinely binds in this fixture, so pre-clamp strictly
        // exceeds the realized (clamped-to-ceiling) discretionary.
        assert!(
            wd.prescribed_discretionary > wd.discretionary,
            "ceiling should bind so pre-clamp ({:?}) strictly exceeds realized ({:?})",
            wd.prescribed_discretionary,
            wd.discretionary
        );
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
        assert_eq!(state.legacy_npv_month_0, 0.0);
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
                pa.stock_allocation_total_portfolio, pb.stock_allocation_total_portfolio,
                "stock_allocation diverged at m={m}"
            );
            assert_eq!(
                pa.spending_tilt, pb.spending_tilt,
                "spending_tilt diverged at m={m}"
            );
        }
        assert_eq!(a.legacy_npv_month_0, b.legacy_npv_month_0);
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
        assert_eq!(s.id(), StrategyId("tpaw-test".into()));
    }

    #[test]
    fn month_offset_computes_from_start() {
        let s = fixture_strategy(12);
        let t0 = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let t6 = Timestamp::from_date(Date::from_ymd(2026, 7, 1).unwrap());
        assert_eq!(s.month_offset(t0), 0);
        assert_eq!(s.month_offset(t6), 6);
    }

    fn fixture_config(horizon: usize) -> TpawConfig {
        TpawConfig {
            id: StrategyId("tpaw-from-view".into()),
            horizon_months: horizon,
            start_at: Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap()),
            shared: TpawPrecomputeShared {
                annual_empirical_log_variance_stocks: 0.04,
                time_preference: 0.0,
                annual_additional_spending_tilt: 0.0,
                bequest_gamma: 4.0,
                legacy_target: 0.0,
            },
            run_inputs: TpawPrecomputeRunInputs {
                expected_monthly_stocks: 1.05_f32.powf(1.0 / 12.0) - 1.0,
                expected_monthly_bonds: 1.02_f32.powf(1.0 / 12.0) - 1.0,
                expected_annual_stocks: 0.05,
                expected_annual_bonds: 0.02,
            },
            withdrawal_start_month: 0,
            default_spending_ceiling: None,
            default_time_preference: TimePreference(0.0),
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
        let result = TpawStrategy::from_view(fixture_config(12), &view, window);
        assert_eq!(result.err(), Some(TpawError::MissingGamma));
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
        let s = TpawStrategy::from_view(fixture_config(12), &view, window).unwrap();
        assert_eq!(s.horizon_months, 12);
        assert_eq!(s.consumption_gamma_by_mfn[0], 2.5_f32);
        assert_eq!(s.params.discretionary_spending_floor, Some(1000.0));
        assert_eq!(s.params.discretionary_spending_ceiling, None);
        // No cashflow events → zero arrays everywhere.
        assert_eq!(s.income_by_mfn, vec![0.0; 12]);
    }

    #[test]
    fn from_view_pins_bequest_gamma_to_consumption_gamma() {
        use preference::{Gamma, PreferenceSnapshot};

        let log = EventLog::in_memory();
        let p = PortfolioState::default();
        let m = market::MarketState::empty();
        let c = cashflow::CashflowState::empty();
        let pr = PreferenceSnapshot {
            gamma: Some(Gamma(3.7)),
            discretionary_spending_floor: Some(Currency::<USD>::new(Decimal::new(40_000, 0))),
            ..PreferenceSnapshot::default()
        };
        let h = sim::HouseholdSnapshot::empty();
        let tax = sim::TaxState::default();
        let hz = domain::time::TimeRange::new(domain::time::Timestamp::now(), 0);
        let view = SimView::new(&log, &p, &m, &c, &pr, &h, &tax, &hz);
        let window =
            cashflow::MfnWindow::from_origin(cashflow::YearMonth::new(2026, 1).unwrap(), 12);
        // The fixture_config sets bequest_gamma = 4.0 (different from the
        // consumption γ = 3.7). from_view should overwrite it.
        let mut cfg = fixture_config(12);
        cfg.shared.bequest_gamma = 1.5;
        let s = TpawStrategy::from_view(cfg, &view, window).unwrap();
        assert!(
            (s.shared.bequest_gamma - 3.7_f32).abs() < 1e-6,
            "bequest_gamma should be pinned to consumption γ (3.7); got {}",
            s.shared.bequest_gamma
        );
    }
}
