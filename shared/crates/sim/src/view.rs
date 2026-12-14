//! `SimView` — typed query facade over `EventLog` for samplers and strategies.
//!
//! Per [ADR 0004](../../../docs/architecture/decisions/0004-view-layer.md)
//! (amended Phase 2a per design D6 + D7, then Phase 3 task 5.5, then
//! merrillfront-3tw task 14 for `TaxState`):
//! `SimView` composes typed sub-views over runner-maintained live state.
//! Six live states are exposed — `PortfolioState`, `MarketState`,
//! `CashflowState`, `PreferenceSnapshot`, `HouseholdSnapshot`, `TaxState`
//! — plus the constant `TimeRange` horizon. The `OnceCell<MarketProjection>`
//! of Phase 1d.6 is gone: `MarketState` lives in the runner now and folds
//! per-turn, eliminating the O(turns²) re-projection identified in
//! `docs/architecture/notes/2026-05-12-test-perf-marketview-quadratic.md`.
//!
//! `SimView::new` is a flat 8-arg constructor — callers always supply
//! all six state borrows plus the horizon. Sub-view accessors return
//! owned views (or `&` borrows for the simpler snapshot/range types),
//! never `Option`.

use crate::action::{self, Action};
use crate::household_state::HouseholdSnapshot;
use crate::portfolio_state::PortfolioState;
use crate::tax_state::{TaxState, TaxView};
use cashflow::CashflowState;
use domain::currency::{Currency, USD};
use domain::symbol::Symbol;
use domain::time::{TimeRange, Timestamp};
use events::EventLog;
use market::MarketState;
use preference::PreferenceSnapshot;

pub use cashflow::CashflowView;
pub use preference::PreferenceView;
pub use sub_views::{MarketView, PortfolioView};

/// Realized-plus-tail price-level series `(YearMonth → P(m), fallback)` —
/// the read-time nominal→real deflation seam (merrillfront-ia0j / ADR 0064).
/// Cashflow occurs before monthly growth: the map carries
/// `P_open(m) = Π_{j<m} (1 + π_j)`; the fallback level deflates
/// any month past the last entry. Threaded by value through the runner's
/// per-turn build (`turn_price_level_series`), the strategy view, and the
/// scoring-path log fold; wrapped in `Option` where absence (no inflation
/// leg) is meaningful.
pub(crate) type PriceLevelSeries = (
    std::collections::BTreeMap<cashflow::schedule::YearMonth, rust_decimal::Decimal>,
    rust_decimal::Decimal,
);

/// Typed query facade over an `EventLog` plus runner-maintained live
/// state. All borrows are required; sub-view accessors never return
/// `Option` for the live states themselves.
pub struct SimView<'a> {
    occurrence_prices: Option<&'a crate::currency_accounting::OccurrencePrices>,
    log: &'a EventLog,
    portfolio: &'a PortfolioState,
    market: &'a MarketState,
    cashflow: &'a CashflowState,
    preference: &'a PreferenceSnapshot,
    household: &'a HouseholdSnapshot,
    tax: &'a TaxState,
    horizon: &'a TimeRange,
    /// PREBUILT price-level series `(YearMonth → P(m), fallback)` for the
    /// cashflow view's read-time nominal→real deflation seam (merrillfront-ia0j
    /// / ADR 0064). The runner constructs this ONCE per turn from its
    /// incrementally-maintained realized `price_level` history plus the active
    /// annuity's expected inflation π̄ (realized behind / expected ahead), and
    /// hands it to the per-turn strategy view via
    /// [`Self::with_price_level_series`]. Supplying it prebuilt keeps the
    /// per-turn `cashflow()` hot path O(1) — the strategy calls `cashflow()`
    /// once per month in its precompute, so re-folding the log there would be
    /// O(months²·log) per path.
    ///
    /// `None` ⇒ the accessor falls back to deriving the series from the log
    /// ([`Self::build_price_level_series`]) — the scoring / completed-path case,
    /// which runs once per path so the fold is cheap. On an inflation-free
    /// fixture neither route attaches a series → byte-identical. **Task 4
    /// SUPPLIES the series on both routes; consumption is Task 5.**
    price_level_series: Option<PriceLevelSeries>,
    /// Runner-owned incremental salary index (9q74) consumed by
    /// [`crate::income_seam::live_salary_read`]. `RefCell` because the index
    /// advances its log cursor lazily AT READ TIME — the log grows mid-turn
    /// (sampler emissions land before strategy views are built), so eager
    /// advancement at view construction would read a stale prefix. `None` ⇒
    /// the read falls back to an ephemeral single-use index (scoring /
    /// completed-path / test views): same records, same fold, byte-identical.
    live_salary_index: Option<&'a std::cell::RefCell<crate::income_seam::LiveSalaryIndex>>,
    /// Runner-owned per-year earned-income withholding-rate table (ADR 0079;
    /// tk `nqm89s`). Borrowed (path-independent, built once before the MC loop)
    /// and forwarded to the `CashflowView` so income reads come back net of
    /// earned-income tax. `None` ⇒ no withholding (frictionless / pre-tax
    /// evaluation, or a hand-built view) → byte-identical to pre-0079.
    withholding_rates: Option<&'a std::collections::BTreeMap<i32, f64>>,
}

impl<'a> SimView<'a> {
    /// Construct a fresh view over `log` + the runner-maintained
    /// states + the run's constant `TimeRange` horizon. Per ADR 0004 D7
    /// (Phase 3 task 5.5 amendment, then merrillfront-3tw task 14
    /// adding `TaxState`): flat 8-arg constructor, no optional plumbing.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        log: &'a EventLog,
        portfolio: &'a PortfolioState,
        market: &'a MarketState,
        cashflow: &'a CashflowState,
        preference: &'a PreferenceSnapshot,
        household: &'a HouseholdSnapshot,
        tax: &'a TaxState,
        horizon: &'a TimeRange,
    ) -> Self {
        Self {
            log,
            portfolio,
            market,
            cashflow,
            preference,
            household,
            tax,
            horizon,
            price_level_series: None,
            occurrence_prices: None,
            live_salary_index: None,
            withholding_rates: None,
        }
    }

    #[must_use]
    pub fn with_occurrence_prices(
        mut self,
        prices: Option<&'a crate::currency_accounting::OccurrencePrices>,
    ) -> Self {
        self.occurrence_prices = prices;
        self
    }

    pub fn cashflow_valuation(
        &self,
        month: cashflow::YearMonth,
    ) -> Option<cashflow::accounting::CashflowValuation> {
        self.occurrence_prices.map(|prices| {
            *prices
                .get(&month)
                .expect("missing occurrence price in native view")
        })
    }

    /// Builder setter for the runner-owned earned-income withholding-rate table
    /// (ADR 0079). Chained after [`Self::new`] by the runner's per-turn and
    /// scoring view constructions so [`Self::cashflow`] / [`Self::cashflow_scored`]
    /// forward it to the `CashflowView`, netting income reads of earned-income
    /// tax. Pass `None` (the default) for frictionless / pre-tax evaluation.
    #[must_use]
    pub fn with_withholding_rates(
        mut self,
        rates: Option<&'a std::collections::BTreeMap<i32, f64>>,
    ) -> Self {
        self.withholding_rates = rates;
        self
    }

    /// Builder setter for the runner-owned incremental salary index (9q74).
    /// Chained after [`Self::new`] by the runner's per-turn view
    /// constructions so [`crate::income_seam::live_salary_read`] advances a
    /// per-path cursor instead of re-walking the whole log every call.
    #[must_use]
    pub fn with_live_salary_index(
        mut self,
        index: &'a std::cell::RefCell<crate::income_seam::LiveSalaryIndex>,
    ) -> Self {
        self.live_salary_index = Some(index);
        self
    }

    /// The runner-threaded incremental salary index, if any (9q74).
    pub(crate) fn live_salary_index(
        &self,
    ) -> Option<&'a std::cell::RefCell<crate::income_seam::LiveSalaryIndex>> {
        self.live_salary_index
    }

    /// Builder setter for the PREBUILT price-level series (merrillfront-ia0j /
    /// ADR 0064). Chained after [`Self::new`] by the runner each turn, supplying
    /// `(YearMonth → P(m), fallback)` so [`Self::cashflow`] forwards it O(1)
    /// instead of re-folding the log on every per-month `cashflow()` call.
    /// Returns `self` so it composes with the flat constructor without
    /// disturbing the ~30 other `SimView::new` call sites. Pass `None` to leave
    /// the view on the log-fold fallback (the scoring path).
    #[must_use]
    pub fn with_price_level_series(mut self, series: Option<PriceLevelSeries>) -> Self {
        self.price_level_series = series;
        self
    }

    /// An explicit cashflow-phase price from the runner's shared forecast.
    /// Missing/gated data is not a unit-price assumption. Only an actual
    /// inflation-free view may supply unit prices without a series.
    pub fn cashflow_price_level(
        &self,
        month: cashflow::YearMonth,
    ) -> Option<rust_decimal::Decimal> {
        if let Some(value) = self.cashflow_valuation(month) {
            return Some(value.usd_price_level());
        }
        match &self.price_level_series {
            Some((prices, _)) => prices.get(&month).copied(),
            None if crate::inflation::selected_symbol(&self.market.projection).is_none() => {
                Some(rust_decimal::Decimal::ONE)
            }
            None => None,
        }
    }

    /// A SHADOW view sharing every component of `self` (log, market,
    /// cashflow, preference, household, tax, horizon, the prebuilt
    /// price-level series) but reading a DIFFERENT portfolio state — the
    /// wealth-view seam (i7ry). An overlay that detaches a sleeve before the
    /// shared fold hands its base strategy `with_portfolio(&sleeve_free)` at
    /// `act` time, so the base SIZES its decisions from exactly the wealth
    /// the fold will EVOLVE. Act-vs-fold wealth divergence is then
    /// unrepresentable: both read one projection instead of each overlay
    /// re-implementing the relationship by hand.
    #[must_use]
    pub fn with_portfolio<'b>(&'b self, portfolio: &'b PortfolioState) -> SimView<'b>
    where
        'a: 'b,
    {
        SimView {
            log: self.log,
            portfolio,
            market: self.market,
            cashflow: self.cashflow,
            preference: self.preference,
            household: self.household,
            tax: self.tax,
            horizon: self.horizon,
            price_level_series: self.price_level_series.clone(),
            occurrence_prices: self.occurrence_prices,
            live_salary_index: self.live_salary_index,
            withholding_rates: self.withholding_rates,
        }
    }

    /// Read-only hypothetical stream view. Actual portfolio/observations and
    /// native currency/withholding conventions are unchanged. Never use this
    /// view to post payments or replace the actual path ledger.
    pub fn with_cashflow_log<'b>(
        &'b self,
        log: &'b EventLog,
        cashflow: &'b CashflowState,
    ) -> SimView<'b>
    where
        'a: 'b,
    {
        let mut result = self.with_portfolio(self.portfolio);
        result.log = log;
        result.cashflow = cashflow;
        result.live_salary_index = None;
        result
    }

    /// Raw log access. Rare — only for projections not yet exposed as
    /// typed sub-views.
    pub fn log(&self) -> &EventLog {
        self.log
    }

    /// Market sub-view over the runner's live `MarketState`. O(1) reads.
    pub fn market(&self) -> MarketView<'_> {
        MarketView::new(&self.market.projection)
    }

    /// Portfolio sub-view over the runner's live `PortfolioState`.
    pub fn portfolio(&self) -> PortfolioView<'_> {
        PortfolioView::new(self.portfolio)
    }

    /// Preview the same L1 operations the runner will apply, retaining this
    /// view's FX, price-level and withholding treatment. Used only when a
    /// housing decision changes the current budget; the live log is untouched.
    pub fn preview_housing_cashflow(
        &self,
        actions: &[crate::action::Action],
        t: domain::time::Timestamp,
    ) -> (f64, f64, f64) {
        let mut cashflow = self.cashflow.clone();
        let mut log = EventLog::in_memory();
        let actor = events::Actor::System(events::SystemActor::InitialPlanIngest);
        let mut counter = 0;
        let mut ctx = crate::runner::EmitCtx {
            log: &mut log,
            t,
            actor: &actor,
            seed: 0,
            event_id_counter: &mut counter,
        };
        crate::runner::apply_cashflow_registrations(actions, &mut cashflow, &mut ctx);
        crate::runner::apply_cashflow_stops(actions, &mut cashflow, &mut ctx);
        crate::runner::apply_cashflow_modifications(actions, &mut cashflow, &mut ctx);
        let mut shadow = self.with_portfolio(self.portfolio);
        shadow.cashflow = &cashflow;
        let window =
            cashflow::MfnWindow::from_origin(cashflow::schedule::YearMonth::from_date(t.date()), 1);
        let (mut income, mut essential, mut flexible) = ([0.0], [0.0], [0.0]);
        shadow.cashflow().income_essential_flex_by_mfn(
            window,
            &mut income,
            &mut essential,
            &mut flexible,
        );
        (income[0], essential[0], flexible[0])
    }

    /// Build the REALIZED price-level series from the log (merrillfront-ia0j /
    /// ADR 0064) — the inflation-axis analogue of the FX `levels_by_month` fold
    /// in [`Self::cashflow_scored`]. Folds the selected observed inflation
    /// leg into `P(m) = Π_{j≤m} (1 + π_j)` (`P(0)=1`) — the SAME accumulation
    /// the runner does live (`runner.rs:367`), reconstructed from the log
    /// exactly as the FX fold reconstructs the CAD/USD series.
    ///
    /// This is the SCORING / completed-path route: the path is fully realized,
    /// so the whole horizon is covered by realized months and there is NO
    /// expected-ahead tail to add (that tail only exists mid-run, on the
    /// per-turn view, where the runner prebuilds it — see
    /// [`build_price_level_series_from_realized`]). The fallback is the terminal
    /// realized level `P(now)`, so a month beyond the last observation (an
    /// early-terminated path) deflates at the last realized level — the
    /// flat-FX-fallback analogue. Runs once per path, so the fold is cheap.
    ///
    /// `None` ⇒ no supported inflation leg in the log (a fixture / no-inflation
    /// path): no series is built and the caller leaves the view
    /// price-level-free → byte-identical to the pre-ia0j sum.
    fn build_price_level_series(&self) -> Option<PriceLevelSeries> {
        use rust_decimal::prelude::ToPrimitive;
        let infl_symbol = crate::inflation::selected_symbol(&self.market.projection)?;

        // Fold the selected per-month series into a sorted month→rate map.
        let mut rate_by_month: std::collections::BTreeMap<cashflow::schedule::YearMonth, f64> =
            std::collections::BTreeMap::new();
        for env in self.log.iter() {
            if env.variant != "MarketEvent::ReturnsObserved" {
                continue;
            }
            if let Ok(market::MarketEvent::ReturnsObserved { symbol, return_ }) =
                market::codec::decode(env)
            {
                if symbol == infl_symbol {
                    let ym = cashflow::schedule::YearMonth::from_date(env.occurred_at.date());
                    rate_by_month.insert(ym, return_.value().to_f64().unwrap_or(0.0));
                }
            }
        }
        Some(build_price_level_series_from_realized(&rate_by_month))
    }

    /// Cashflow sub-view over the runner's live `CashflowState`.
    ///
    /// bead 1th / ADR 0054: when the path's market state carries a realized
    /// `SYNTH_CADUSD` level (the FX leg), the view is built FX-aware so that
    /// `CurrencyFacet::Cad` cashflows convert to the USD numéraire at that
    /// path rate at the shared ledger boundary. This is strategy-agnostic —
    /// every consumer (`essential_per_month`/`flex_per_month`/`sum_by_mfn`,
    /// across TPAW/SPAW/…) sees the converted amounts. When no FX leg is
    /// present (a market sampler without `SYNTH_CADUSD`), the view falls back
    /// to parity → byte-identical to the pre-1th sum, so default-USD plans
    /// and existing goldens don't churn.
    ///
    /// merrillfront-ia0j / ADR 0064: when the path carries a supported observed
    /// inflation leg, the view also carries a `price_level_by_month`
    /// series (realized behind / expected ahead) for the read-time nominal→real
    /// deflation of nominal flows. A path with no inflation leg does not get
    /// the series, preserving the unit-price convention of legacy fixtures.
    pub fn cashflow(&self) -> CashflowView<'_> {
        if let Some(prices) = self.occurrence_prices {
            return self.attach_withholding(
                CashflowView::new(self.cashflow)
                    .with_valuations(std::borrow::Cow::Borrowed(prices)),
            );
        }
        let fx_symbol = Symbol::new("SYNTH_CADUSD");
        let fx = self.market.projection.latest(&fx_symbol).map(|level| {
            let observed_at = self
                .market
                .projection
                .latest_at(&fx_symbol)
                .unwrap_or(self.horizon.start_at);
            (level.value(), observed_at)
        });
        // Prefer the runner-prebuilt series (O(1), realized behind + expected
        // ahead) on the per-turn hot path; fall back to the log-fold only when
        // it is absent (so a hand-built `SimView` still gets a realized series).
        //
        // j515.1 / j515.5 copy-elision: the prebuilt series is BORROWED straight
        // through to the borrowing constructor — NO clone on the hot path. The
        // strategy calls `cashflow()` ~4×/turn and the series grows toward the
        // 720-month horizon, so the old per-call deep `.clone()` of the prebuilt
        // `BTreeMap` was O(turns²) transient allocation (the top self-time symbol
        // in a `sample` profile of the inflation-live canonical score). j515.5
        // carries the series as a `Cow` into the view so the prebuilt arm is
        // `Cow::Borrowed` (zero-copy) and the log-fold FALLBACK is `Cow::Owned`
        // (MOVED into the view — its owner has nowhere to live as long as the
        // returned view). `price` is `Option<(Cow<_>, Decimal)>`: byte-identical
        // numbers on both arms; only the tag (borrowed vs owned) differs.
        let price: Option<(
            std::borrow::Cow<
                '_,
                std::collections::BTreeMap<cashflow::schedule::YearMonth, rust_decimal::Decimal>,
            >,
            rust_decimal::Decimal,
        )> = match &self.price_level_series {
            Some((map, fallback)) => Some((std::borrow::Cow::Borrowed(map), *fallback)),
            None => self
                .build_price_level_series()
                .map(|(map, fallback)| (std::borrow::Cow::Owned(map), fallback)),
        };
        let view = match (fx, price) {
            // FX + price level: compose both per-month axes. The per-turn
            // strategy view reads a one-month window, so a FLAT FX rate is
            // per-month-correct (its `latest` IS this month's rate); express
            // it as a single-entry fallback so the composing constructor
            // carries both axes.
            (Some((fx_level, observed_at)), Some((pl_map, pl_fallback))) => {
                let fx_map = std::collections::BTreeMap::new();
                // `pl_map` is a `Cow` (Borrowed prebuilt / Owned log-fold),
                // passed into the constructor by value — no clone (j515.5).
                CashflowView::with_fx_and_price_level_per_month(
                    self.cashflow,
                    &fx_map,
                    fx_level,
                    observed_at,
                    pl_map,
                    pl_fallback,
                )
            }
            // FX only (no inflation leg): byte-identical to the pre-ia0j flat view.
            (Some((fx_level, observed_at)), None) => {
                CashflowView::with_fx(self.cashflow, fx_level, observed_at)
            }
            // Price level only (no FX leg).
            (None, Some((pl_map, pl_fallback))) => {
                CashflowView::with_price_level_per_month(self.cashflow, pl_map, pl_fallback)
            }
            // Neither: byte-identical plain view.
            (None, None) => CashflowView::new(self.cashflow),
        };
        // ADR 0079: forward the withholding table so income reads net out
        // earned-income tax. `None` ⇒ unchanged view (byte-identical).
        self.attach_withholding(view)
    }

    /// Attach the runner-owned withholding table to a constructed view, if any
    /// (ADR 0079). Factored so [`Self::cashflow`] and [`Self::cashflow_scored`]
    /// apply it identically.
    #[inline]
    fn attach_withholding<'v>(&self, view: CashflowView<'v>) -> CashflowView<'v>
    where
        'a: 'v,
    {
        match self.withholding_rates {
            Some(rates) => view.with_withholding_rates(rates),
            None => view,
        }
    }

    /// Cashflow sub-view for SCORING — converts each `CurrencyFacet::Cad` flow
    /// at the rate realized in ITS OWN month, not the single terminal rate
    /// (merrillfront-a9dj fix).
    ///
    /// [`cashflow`](Self::cashflow) builds a FLAT view at `latest(SYNTH_CADUSD)`.
    /// That is correct for a per-TURN consumer (the strategy reads a one-month
    /// window, and at turn m the latest IS month m's rate), but WRONG for the
    /// scorer, which reads the whole horizon at once on a `view_for_completed_path`
    /// whose `latest` is the TERMINAL month's rate — collapsing the realized FX
    /// series to one point and revaluing every month's CAD essentials/flex at the
    /// final rate. This folds the path log's per-month `SYNTH_CADUSD` levels into
    /// a `YearMonth → level` map so each month is valued at the rate it was
    /// funded at. Months absent from the map fall back to `latest` (matching the
    /// flat view). No FX leg ⇒ parity, identical to [`cashflow`](Self::cashflow).
    pub fn cashflow_scored(&self) -> CashflowView<'_> {
        if self.occurrence_prices.is_some() {
            return self.cashflow();
        }
        let fx_symbol = Symbol::new("SYNTH_CADUSD");
        let latest = self.market.projection.latest(&fx_symbol);
        let Some(level) = latest else {
            return self.cashflow();
        };
        // Fold the path log into per-month CAD/USD levels (USD/CAD). One pass;
        // the scorer runs once per path, so this is not on the per-turn hot path.
        let mut levels_by_month: std::collections::BTreeMap<
            cashflow::schedule::YearMonth,
            rust_decimal::Decimal,
        > = std::collections::BTreeMap::new();
        for env in self.log.iter() {
            if env.variant != "MarketEvent::ReturnsObserved" {
                continue;
            }
            if let Ok(market::MarketEvent::ReturnsObserved { symbol, return_ }) =
                market::codec::decode(env)
            {
                if symbol == fx_symbol {
                    let ym = cashflow::schedule::YearMonth::from_date(env.occurred_at.date());
                    levels_by_month.insert(ym, return_.value());
                }
            }
        }
        let observed_at = self
            .market
            .projection
            .latest_at(&fx_symbol)
            .unwrap_or(self.horizon.start_at);
        // merrillfront-ia0j / ADR 0064: compose the per-month price-level series
        // (realized behind / expected ahead) onto the same scoring view, so the
        // scorer can deflate nominal annuity flows per-month (Task 5). The
        // scoring view runs on a fully-realized completed path, so the log-fold
        // (realized-only) is correct and cheap (once per path); prefer a
        // prebuilt series if one was set. Absent a supported inflation leg, no
        // series is attached → byte-identical to the FX-only scoring view.
        // j515.1 / j515.5 copy-elision (mirrors `cashflow()`): carry the series
        // as a `Cow` — `Borrowed` for a prebuilt series, `Owned` for the
        // log-fold (moved into the view). Value-preserving — the scorer runs
        // once per path so this is not the O(turns²) hot path, but the same
        // Cow shape keeps the two seams identical.
        let price: Option<(
            std::borrow::Cow<
                '_,
                std::collections::BTreeMap<cashflow::schedule::YearMonth, rust_decimal::Decimal>,
            >,
            rust_decimal::Decimal,
        )> = match &self.price_level_series {
            Some((map, fallback)) => Some((std::borrow::Cow::Borrowed(map), *fallback)),
            None => self
                .build_price_level_series()
                .map(|(map, fallback)| (std::borrow::Cow::Owned(map), fallback)),
        };
        let view = match price {
            Some((pl_map, pl_fallback)) => CashflowView::with_fx_and_price_level_per_month(
                self.cashflow,
                &levels_by_month,
                level.value(),
                observed_at,
                pl_map,
                pl_fallback,
            ),
            None => CashflowView::with_fx_per_month(
                self.cashflow,
                &levels_by_month,
                level.value(),
                observed_at,
            ),
        };
        // ADR 0079: the scorer reads income net of earned-income tax too, so
        // realized take-home pay (not gross) is what funds the spending it reports.
        self.attach_withholding(view)
    }

    /// Preference sub-view over the runner-supplied `PreferenceSnapshot`.
    pub fn preference(&self) -> PreferenceView<'_> {
        PreferenceView::new(self.preference)
    }

    /// Household snapshot (Phase 3 task 5.5). Read-only borrow; the
    /// `HouseholdSnapshot` carries its own accessors (`id`,
    /// `n_alive_members`, `alive_member_ids`, `age_at`, `sex_of`) without a
    /// separate view facade — single-callsite reads at sampler /
    /// scorer init time, not hot-path.
    pub fn household(&self) -> &HouseholdSnapshot {
        self.household
    }

    /// Tax sub-view over the runner's optional native pre-decision forecast.
    /// `is_computed()` is false when this evaluator/rewriter stack has not
    /// supplied a projection; absence must not be mistaken for zero tax.
    pub fn tax(&self) -> TaxView<'_> {
        TaxView::new(self.tax)
    }

    /// Run horizon — `start_at` + `len_months`. Constant for the
    /// duration of a path. Borrowed; copy via `*view.horizon()` if
    /// you need ownership.
    pub fn horizon(&self) -> &TimeRange {
        self.horizon
    }

    /// Realized withdrawal at month-from-start `m` (zero-indexed),
    /// projected from `Action::Withdrawal` envelopes in the log. Returns
    /// `None` if the strategy emitted no withdrawal at that month.
    ///
    /// Walks the log on each call (O(log size)); strategies that need
    /// it for every month see total O(log·horizon). Acceptable for
    /// tests / one-off lookups; NOT for per-month iteration — see
    /// [`Self::collect_withdrawals_by_month`] for the O(log) one-shot
    /// preferred by scoring's per-month loop.
    ///
    /// This is what was spent: the decision less what its funding left
    /// unpaid (`crate::unpaid_spending`), as [`Self::collect_withdrawals_by_month`].
    pub fn withdrawal_at_month(&self, m: u32) -> Option<action::WithdrawalDecision> {
        let target = self.horizon.start_at;
        let mut first: Option<action::WithdrawalDecision> = None;
        let mut unpaid = Currency::<USD>::zero();
        for env in self.log.iter() {
            if env.variant == crate::unpaid_spending::VARIANT
                && month_index(env.occurred_at, target) == m
            {
                unpaid = unpaid + unpaid_amount(env);
                continue;
            }
            if env.variant != "Action::Withdrawal" {
                continue;
            }
            if month_index(env.occurred_at, target) != m {
                continue;
            }
            if let Ok(Action::Withdrawal(w)) = action::codec::decode(env) {
                // merrillfront-0nwa: single source of truth. `WithOverlay::new`
                // rejects a `Withdrawal`-emitting component (ADR 0026 §4 /
                // ADR 0111 — only the base drives that channel), so at most
                // one envelope per month is reachable today and this loop keeps
                // the first match (the original first-match semantics). If a
                // future multi-withdrawal strategy lands, BOTH this path and
                // `collect_withdrawals_by_month` must SUM the per-month
                // envelopes — they disagree on WHICH single envelope to keep
                // (first vs last), so silently keeping one drops the rest. Fire
                // loudly until summing is implemented; in release builds the
                // first match is returned (the pre-0nwa behavior).
                debug_assert!(
                    first.is_none(),
                    "multiple Action::Withdrawal envelopes at month {m}; \
                     summing is not yet implemented (merrillfront-0nwa)"
                );
                if first.is_none() {
                    first = Some(w);
                }
            }
        }
        first.map(|w| w.less_unpaid(unpaid))
    }

    /// Pre-bucket the log's `Action::Withdrawal` envelopes by
    /// month-from-`horizon.start_at`. One linear pass over the log;
    /// callers (typically `score_path`) iterate the returned vec by
    /// month index instead of calling `withdrawal_at_month` per month.
    ///
    /// v1.0.6 perf fix: prior to this, `score_path`'s
    /// `for m in 0..cap { view.withdrawal_at_month(m) }` was O(log·horizon)
    /// per path. The v1.0.5 profile (post-Timestamp cache) showed
    /// `withdrawal_at_month` at ~25% of serial samples. Pre-bucketing
    /// collapses it to O(log) — one pass at scoring entry.
    ///
    /// Returns `Vec<Option<WithdrawalDecision>>` of length `horizon.len_months`;
    /// index `m` holds the decision for that month-from-start, or `None`
    /// if no `Action::Withdrawal` envelope occurred there.
    ///
    /// Envelopes whose `occurred_at` falls outside `[0, horizon.len_months)`
    /// are silently skipped (consistent with `withdrawal_at_month`'s
    /// monthly-grain semantics).
    ///
    /// Each month's withdrawal is what was spent: the decision less what its
    /// funding left unpaid, logged after the month's consumption fold
    /// (`crate::unpaid_spending`). A need no account could pay is spent less,
    /// so scoring sees it as a shortfall, not as consumption.
    pub fn collect_withdrawals_by_month(&self) -> Vec<Option<action::WithdrawalDecision>> {
        let target = self.horizon.start_at;
        let len = self.horizon.len_months as usize;
        let mut by_month: Vec<Option<action::WithdrawalDecision>> =
            std::iter::repeat_with(|| None).take(len).collect();
        let mut unpaid: Vec<(usize, Currency<USD>)> = Vec::new();
        for env in self.log.iter() {
            if env.variant == crate::unpaid_spending::VARIANT {
                let m = month_index(env.occurred_at, target) as usize;
                if m < len {
                    unpaid.push((m, unpaid_amount(env)));
                }
                continue;
            }
            if env.variant != "Action::Withdrawal" {
                continue;
            }
            let m = month_index(env.occurred_at, target) as usize;
            if m >= len {
                continue;
            }
            if let Ok(Action::Withdrawal(w)) = action::codec::decode(env) {
                // merrillfront-0nwa: keep the FIRST envelope per month, matching
                // `withdrawal_at_month` (previously this overwrote — last wins —
                // so the two paths disagreed about which envelope survived a
                // multi-Withdrawal month). One emitter per month is reachable
                // today (ADR 0026 §4); a future multi-withdrawal strategy must
                // SUM both paths rather than keep one. Fire loudly until then.
                debug_assert!(
                    by_month[m].is_none(),
                    "multiple Action::Withdrawal envelopes at month {m}; \
                     summing is not yet implemented (merrillfront-0nwa)"
                );
                if by_month[m].is_none() {
                    by_month[m] = Some(w);
                }
            }
        }
        for (m, amount) in unpaid {
            if let Some(w) = by_month[m].as_mut() {
                *w = w.less_unpaid(amount);
            }
        }
        by_month
    }

    /// Per-month **pre-clamp** prescribed discretionary, one linear pass over
    /// the log — the read seam for surplus-capacity scoring (uvzl.13).
    ///
    /// Projects each `Action::Withdrawal`'s
    /// [`prescribed_discretionary`](action::WithdrawalDecision::prescribed_discretionary)
    /// (uvzl.11) — what TPAW/SPAW *would* sustainably spend before the
    /// floor/ceiling clamp — off the same `WithdrawalDecision` stream
    /// [`Self::collect_withdrawals_by_month`] walks. Unlike the realized
    /// `discretionary`, this lets an intervention that lifts sustainable
    /// lifetime spend (e.g. an annuity) register even when the realized draw is
    /// ceiling-clamped.
    ///
    /// Returns a `Vec<Option<f64>>` of length `horizon.len_months`; index `m`
    /// holds the prescribed discretionary (dollars, via the same
    /// `.to_f64_lossy()` idiom scoring uses for the other
    /// withdrawal buckets) for that month-from-start, or `None` if no
    /// `Action::Withdrawal` envelope occurred there. Out-of-horizon envelopes
    /// are skipped, mirroring [`Self::collect_withdrawals_by_month`].
    pub fn prescribed_discretionary_by_month(&self) -> Vec<Option<f64>> {
        let target = self.horizon.start_at;
        let len = self.horizon.len_months as usize;
        let mut by_month: Vec<Option<f64>> = std::iter::repeat_with(|| None).take(len).collect();
        for env in self.log.iter() {
            if env.variant != "Action::Withdrawal" {
                continue;
            }
            let m = month_index(env.occurred_at, target) as usize;
            if m >= len {
                continue;
            }
            if let Ok(Action::Withdrawal(w)) = action::codec::decode(env) {
                by_month[m] = Some(w.prescribed_discretionary.to_f64_lossy());
            }
        }
        by_month
    }

    /// Stock fraction prescribed by the strategy at month `m`
    /// (0 = horizon start), read from the logged `Action::Allocation`.
    /// Returns `None` if no allocation was logged at that month.
    ///
    /// Walks the log on each call (O(log size)), mirroring
    /// [`Self::withdrawal_at_month`]'s log-walk style. Turn-0 allocation is
    /// deterministic across MC paths (computed from initial wealth/NPV before
    /// any returns), making `allocation_at_month(0)` a useful per-study
    /// diagnostic for `PolicyScore::prescribed_equity_pct`.
    pub fn allocation_at_month(&self, m: u32) -> Option<f32> {
        let target = self.horizon.start_at;
        for env in self.log.iter() {
            if env.variant != "Action::Allocation" {
                continue;
            }
            if month_index(env.occurred_at, target) != m {
                continue;
            }
            if let Ok(Action::Allocation(a)) = action::codec::decode(env) {
                return Some(a.stock_fraction);
            }
        }
        None
    }

    /// Household portfolio net worth recorded at month-from-`horizon.start_at`
    /// `m`, projected from the runner's `PortfolioEvent::BalanceObserved`
    /// snapshot (ADR 0061). Returns `None` if no snapshot was recorded at that
    /// month (the default: snapshots are emitted only at configured
    /// `snapshot_months`).
    ///
    /// Walks the log on each call (O(log size)), mirroring
    /// [`Self::withdrawal_at_month`]'s log-walk style. Returns the balance as
    /// `f64` for the scoring hot path (lower-tail CVaR over net worth).
    pub fn net_worth_at_snapshot(&self, m: u32) -> Option<f64> {
        use rust_decimal::prelude::ToPrimitive;
        let target = self.horizon.start_at;
        for env in self.log.iter() {
            if env.variant != "PortfolioEvent::BalanceObserved" {
                continue;
            }
            if month_index(env.occurred_at, target) != m {
                continue;
            }
            if let Ok(portfolio::PortfolioEvent::BalanceObserved { total }) =
                portfolio::codec::portfolio::decode(env)
            {
                return total.amount().to_f64();
            }
        }
        None
    }
}

fn month_index(t: Timestamp, start: Timestamp) -> u32 {
    t.months_since(start)
}

/// The amount a logged `crate::unpaid_spending` receipt left unpaid.
fn unpaid_amount(env: &events::EventEnvelope) -> Currency<USD> {
    crate::unpaid_spending::UnpaidSpending::decode(env)
        .expect("invalid unpaid spending receipt")
        .amount
}

/// Accumulate a per-month inflation-rate map into a realized price-level series
/// `(YearMonth → P_open(m), fallback)` for pre-growth cashflows.
/// `P_open(m) = Π_{j<m} (1 + π_j)`, t0-anchored (first month = 1.0);
/// the `BTreeMap` iterates in `YearMonth` order so the running product is
/// well-defined. The fallback is the TERMINAL realized level `P(last)` — a
/// month past the last observation deflates at the last realized level (the
/// flat-FX-fallback analogue). An empty input yields an empty map + fallback
/// `1.0` (identity).
fn build_price_level_series_from_realized(
    rate_by_month: &std::collections::BTreeMap<cashflow::schedule::YearMonth, f64>,
) -> PriceLevelSeries {
    let mut levels: std::collections::BTreeMap<
        cashflow::schedule::YearMonth,
        rust_decimal::Decimal,
    > = std::collections::BTreeMap::new();
    let mut p: f64 = 1.0;
    for (ym, rate) in rate_by_month {
        levels.insert(*ym, crate::inflation::advance_price_level(&mut p, *rate));
    }
    let fallback = rust_decimal::Decimal::from_f64_retain(p).expect("validated price level");
    (crate::inflation::cashflow_opening_levels(&levels), fallback)
}

/// Build the per-turn price-level series the runner hands to the strategy view
/// (merrillfront-ia0j / ADR 0064): the realized levels `realized` (P(m) for
/// months ≤ `now`, maintained incrementally by the runner from `runner.rs:367`)
/// EXTENDED with an expected-ahead tail over `(now, horizon_end]`, compounding
/// the terminal realized level `P(now)` at the annual expected inflation
/// `pi_annual`:
///
/// `P(m) = P(now) · (1 + π̄)^((m − now)/12)` for `m > now`.
///
/// Converts the completed/expected closing map to cashflow OPENING levels
/// after extending it. Next month opens at today's closing price, before next
/// month's expected inflation. The fallback remains today's closing `P(now)` (the
/// flat-FX-fallback analogue). `pi_annual = 0.0` ⇒ a flat tail. When `realized`
/// is empty (no inflation realized yet) the tail anchors at `1.0`. This is the
/// O(horizon) per-turn construction that keeps the strategy's repeated
/// `cashflow()` calls off the O(log) fold.
pub(crate) fn extend_price_level_with_expected_tail(
    realized: &std::collections::BTreeMap<cashflow::schedule::YearMonth, rust_decimal::Decimal>,
    pi_annual: f64,
    horizon_start: cashflow::schedule::YearMonth,
    horizon_len_months: u32,
) -> PriceLevelSeries {
    use rust_decimal::prelude::ToPrimitive;
    let mut levels = realized.clone();
    // Terminal realized level P(now) and the last realized month. BTreeMap is
    // ordered, so the last entry is the most-recent month. Before the first
    // month nothing is realized: the tail starts there, from the opening
    // level of one.
    let (first, p_now) = match realized.iter().next_back() {
        Some((ym, p)) => (ym.add_months(1), p.to_f64().unwrap_or(1.0)),
        None => (horizon_start, 1.0),
    };
    let fallback =
        rust_decimal::Decimal::from_f64_retain(p_now).unwrap_or(rust_decimal::Decimal::ONE);
    // Inclusive horizon-end month (start + len_months).
    let horizon_end = horizon_start.add_months(horizon_len_months as usize);
    let mut m = first;
    let mut months_ahead: usize = 1;
    while m <= horizon_end {
        let factor = (1.0 + pi_annual).powf(months_ahead as f64 / 12.0);
        let p_future = p_now * factor;
        levels.insert(
            m,
            rust_decimal::Decimal::from_f64_retain(p_future).unwrap_or(rust_decimal::Decimal::ONE),
        );
        m = m.add_months(1);
        months_ahead += 1;
    }
    (crate::inflation::cashflow_opening_levels(&levels), fallback)
}

mod sub_views {
    use crate::portfolio_state::PortfolioState;
    use domain::currency::{Currency, USD};
    use domain::rate::ReturnRate;
    use domain::symbol::Symbol;
    use market::MarketProjection;
    use rust_decimal::Decimal;
    use rust_decimal::prelude::{FromPrimitive, ToPrimitive};

    /// Typed read facade for market observations. Holds a borrowed
    /// reference into the runner's `MarketState::projection`.
    ///
    /// Exposes both Decimal (`Currency`/`ReturnRate`) and `_f64` accessors
    /// per ADR 0006: the Decimal form is for correctness paths
    /// (audit, persistence); the `_f64` form is for the simulator hot
    /// path.
    pub struct MarketView<'a> {
        state: &'a MarketProjection,
    }

    impl<'a> MarketView<'a> {
        pub fn new(state: &'a MarketProjection) -> Self {
            Self { state }
        }

        /// Latest observed return for `symbol`, as `ReturnRate` (Decimal-
        /// backed). Returns `None` if the symbol has no observations.
        pub fn latest_return(&self, symbol: &Symbol) -> Option<ReturnRate> {
            self.state.latest(symbol)
        }

        /// Source date of the latest observation, for current-calendar contracts.
        pub fn latest_observed_at(&self, symbol: &Symbol) -> Option<domain::time::Timestamp> {
            self.state.latest_at(symbol)
        }

        /// Latest observed return for `symbol`, converted to `f64` for
        /// hot-path use. Returns `None` if the symbol has no observations.
        /// Conversion from `Decimal` to `f64` is lossless for the 7-digit
        /// precision range of observable f32 returns.
        pub fn latest_return_f64(&self, symbol: &Symbol) -> Option<f64> {
            self.latest_return(symbol).and_then(|r| r.value().to_f64())
        }

        /// Observed inflation in the shared nominal/real accounting numeraire.
        pub fn observed_inflation(&self) -> Option<f64> {
            crate::inflation::observed_monthly(self.state)
        }

        /// Number of symbols with at least one observation in the
        /// projected log.
        pub fn symbol_count(&self) -> usize {
            self.state.symbol_count()
        }
    }

    /// Typed read facade for the live `PortfolioState`.
    ///
    /// Exposes both Decimal (`Currency<USD>`) and `_f64` accessors per ADR
    /// 0006: Decimal for correctness paths (audit), `_f64` for the
    /// simulator hot path.
    pub struct PortfolioView<'a> {
        state: &'a PortfolioState,
    }

    impl<'a> PortfolioView<'a> {
        pub fn new(state: &'a PortfolioState) -> Self {
            Self { state }
        }

        /// Current portfolio balance in `Currency<USD>` (Decimal-backed).
        /// Converts from the hot-path f64; conversion happens at read time,
        /// not in the inner loop. Returns 0 if the f64 → Decimal conversion
        /// fails (only possible for non-finite f64, which is a runner-side
        /// invariant violation — log and recover, do not crash the path).
        pub fn balance(&self) -> Currency<USD> {
            let dec = Decimal::from_f64(self.state.balance).unwrap_or(Decimal::ZERO);
            Currency::<USD>::new(dec)
        }

        /// Current portfolio balance as f64. Hot-path accessor: no Decimal
        /// roundtrip.
        pub fn balance_f64(&self) -> f64 {
            self.state.balance
        }

        /// Household **net worth** as f64 (ADR 0074 Decision 3): investable
        /// balance plus owned-home equity. Equals [`Self::balance_f64`] when the
        /// household owns no home. Read by the terminal-wealth / bequest /
        /// net-worth-snapshot consumers, which count the estate, NOT by the
        /// strategy's spending+allocation logic, which plans against the spendable
        /// [`Self::balance_f64`].
        pub fn net_worth_f64(&self) -> f64 {
            self.state.net_worth_f64()
        }

        /// Current total-portfolio stock allocation fraction, 0..1, as f32.
        pub fn stock_fraction(&self) -> f32 {
            self.state.stock_fraction
        }

        /// Underlying live [`PortfolioState`]. Required by strategies (and
        /// other consumers) that need per-account introspection — e.g.
        /// `proportional_by_balance` for per-account withdrawal attribution
        /// during the v2.0.0 migration window (merrillfront-3tw Tasks 15-17).
        pub fn state(&self) -> &PortfolioState {
            self.state
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::household_state::HouseholdSnapshot;
    use crate::portfolio_state::PortfolioState;
    use crate::tax_state::TaxState;
    use cashflow::CashflowState;
    use domain::id::EventId;
    use domain::rate::ReturnRate;
    use domain::symbol::Symbol;
    use domain::time::{TimeRange, Timestamp};
    use events::{Actor, EventEnvelope, SamplerId, SystemActor};
    use market::{MarketEvent, MarketState};
    use preference::PreferenceSnapshot;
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
        market::codec::encode(&payload, EventId::new(), at, at, actor())
    }

    /// Test helper: bundles default-empty states for tests that don't care
    /// about specific state values. Hold this alongside the log; pass refs
    /// into `SimView::new`.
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
                horizon: TimeRange::new(ts(2026, 1), 12),
            }
        }

        fn view<'a>(&'a self, log: &'a events::EventLog) -> SimView<'a> {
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

    #[test]
    fn expected_cashflow_tail_starts_at_the_last_closing_price() {
        let january = cashflow::YearMonth::new(2026, 1).unwrap();
        let february = january.add_months(1);
        let march = january.add_months(2);
        let closing = std::collections::BTreeMap::from([(january, Decimal::new(125, 2))]);
        let (opening, fallback) = super::extend_price_level_with_expected_tail(
            &closing,
            1.1_f64.powi(12) - 1.,
            january,
            3,
        );
        assert_eq!(opening[&january], Decimal::ONE);
        assert_eq!(opening[&february], Decimal::new(125, 2));
        use rust_decimal::prelude::ToPrimitive;
        assert!((opening[&march].to_f64().unwrap() - 1.375).abs() < 1e-12);
        assert_eq!(fallback, Decimal::new(125, 2));
    }

    #[test]
    fn global_inflation_deflates_nominal_income_in_live_and_completed_views() {
        use cashflow::{CashflowEvent, FacetBag, MfnWindow, PathDependenceFacet, YearMonth};
        let mut log = events::EventLog::in_memory();
        let mut market = MarketState::empty();
        let mut level = 1.;
        let mut live = std::collections::BTreeMap::new();
        for (month, rate) in [(1, Decimal::new(10, 2)), (2, Decimal::new(-5, 2))] {
            let env = returns_envelope(crate::inflation::US_CONTRACT, ts(2026, month), rate);
            market.fold(&env);
            log.append(env).unwrap();
            live.insert(
                YearMonth::new(2026, month).unwrap(),
                crate::inflation::advance_price_level(
                    &mut level,
                    crate::runner::realized_monthly_inflation(&market),
                ),
            );
            let event = CashflowEvent::IncomeObserved {
                id: "nominal-pension".into(),
                category: "income".into(),
                member: domain::id::MemberId::from_path_local(0, 0),
                amount: domain::currency::Currency::new(Decimal::from(100)),
                at: ts(2026, month).date(),
                facets: FacetBag {
                    category: cashflow::CategoryFacet::Income,
                    path_dependence: PathDependenceFacet::Nominal,
                    tax: cashflow::TaxFacet::TaxFree,
                    social_insurance: Default::default(),
                    currency: cashflow::CurrencyFacet::Usd,
                },
            };
            log.append(cashflow::codec::encode(
                &event,
                EventId::new(),
                ts(2026, month),
                ts(2026, month),
                actor(),
            ))
            .unwrap();
        }
        let mut states = Empties::new();
        states.market = market;
        states.cashflow = CashflowState::from_log(&log);
        let completed = states.view(&log);
        let observed = completed.build_price_level_series().unwrap();
        assert_eq!(observed.0, crate::inflation::cashflow_opening_levels(&live));
        let window = MfnWindow::from_origin(YearMonth::new(2026, 1).unwrap(), 2);
        let amounts = completed.cashflow().sum_by_mfn(window, |_| true);
        assert!((amounts[0] - 100.).abs() < 1e-10);
        assert!((amounts[1] - 100. / 1.1).abs() < 1e-10);
        assert_eq!(
            amounts,
            completed.cashflow_scored().sum_by_mfn(window, |_| true)
        );
        let hot = states.view(&log).with_price_level_series(Some(observed));
        assert_eq!(amounts, hot.cashflow().sum_by_mfn(window, |_| true));
    }

    #[test]
    #[should_panic(expected = "conflicting observed inflation series")]
    fn conflicting_inflation_sources_are_not_silently_mixed() {
        let mut log = events::EventLog::in_memory();
        for (symbol, rate) in [
            (crate::inflation::US_CONTRACT, 1),
            (crate::inflation::LEGACY, 2),
        ] {
            log.append(returns_envelope(symbol, ts(2026, 1), Decimal::new(rate, 2)))
                .unwrap();
        }
        crate::inflation::observed_monthly(&MarketState::from_log(&log).projection);
    }

    #[test]
    fn empty_log_yields_empty_market_view() {
        let log = events::EventLog::in_memory();
        let e = Empties::new();
        let view = e.view(&log);
        let market = view.market();
        assert_eq!(market.symbol_count(), 0);
        assert!(market.latest_return(&Symbol::new("X")).is_none());
        assert!(market.latest_return_f64(&Symbol::new("X")).is_none());
    }

    #[test]
    fn market_view_reads_latest_observation() {
        let mut log = events::EventLog::in_memory();
        log.append(returns_envelope("S", ts(2026, 1), Decimal::new(73, 4)))
            .unwrap();

        let portfolio = PortfolioState::default();
        let market = MarketState::from_log(&log);
        let cashflow = CashflowState::empty();
        let preference = PreferenceSnapshot::default();
        let household = HouseholdSnapshot::empty();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 12);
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
        let m = view.market();
        assert_eq!(
            m.latest_return(&Symbol::new("S")),
            Some(ReturnRate::new(Decimal::new(73, 4)))
        );
    }

    #[test]
    fn f64_accessor_agrees_with_decimal_accessor() {
        let mut log = events::EventLog::in_memory();
        log.append(returns_envelope("S", ts(2026, 1), Decimal::new(73, 4)))
            .unwrap();

        let portfolio = PortfolioState::default();
        let market = MarketState::from_log(&log);
        let cashflow = CashflowState::empty();
        let preference = PreferenceSnapshot::default();
        let household = HouseholdSnapshot::empty();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 12);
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
        let m = view.market();
        let dec = m.latest_return(&Symbol::new("S")).unwrap();
        let f64_val = m.latest_return_f64(&Symbol::new("S")).unwrap();

        use rust_decimal::prelude::ToPrimitive;
        let dec_as_f64 = dec.value().to_f64().unwrap();
        assert!(
            (f64_val - dec_as_f64).abs() < 1e-12,
            "f64 and Decimal accessors must agree: f64={f64_val} dec={dec_as_f64}"
        );
    }

    #[test]
    fn market_view_is_repeatable_within_simview_lifetime() {
        let mut log = events::EventLog::in_memory();
        log.append(returns_envelope("S", ts(2026, 1), Decimal::new(73, 4)))
            .unwrap();

        let portfolio = PortfolioState::default();
        let market = MarketState::from_log(&log);
        let cashflow = CashflowState::empty();
        let preference = PreferenceSnapshot::default();
        let household = HouseholdSnapshot::empty();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 12);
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
        let first = view.market().latest_return(&Symbol::new("S"));
        let second = view.market().latest_return(&Symbol::new("S"));
        assert_eq!(first, second);
        assert!(first.is_some());
    }

    #[test]
    fn log_accessor_returns_underlying_log() {
        let log = events::EventLog::in_memory();
        let e = Empties::new();
        let view = e.view(&log);
        assert_eq!(view.log().len(), 0);
    }

    #[test]
    fn portfolio_view_reads_balance_and_allocation() {
        let log = events::EventLog::in_memory();
        let portfolio = PortfolioState::new(100_000.0, 0.6);
        let market = MarketState::empty();
        let cashflow = CashflowState::empty();
        let preference = PreferenceSnapshot::default();
        let household = HouseholdSnapshot::empty();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 12);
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
        let p = view.portfolio();
        assert_eq!(p.balance_f64(), 100_000.0);
        assert_eq!(p.stock_fraction(), 0.6);
    }

    #[test]
    fn portfolio_view_decimal_roundtrip_matches_f64() {
        use rust_decimal::prelude::ToPrimitive;
        let log = events::EventLog::in_memory();
        let portfolio = PortfolioState::new(50_000.5, 0.5);
        let market = MarketState::empty();
        let cashflow = CashflowState::empty();
        let preference = PreferenceSnapshot::default();
        let household = HouseholdSnapshot::empty();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 12);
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
        let p = view.portfolio();
        let dec_as_f64 = p.balance().amount().to_f64().unwrap();
        assert!((dec_as_f64 - 50_000.5).abs() < 1e-9);
    }

    #[test]
    fn portfolio_view_does_not_alias_after_drop() {
        let log = events::EventLog::in_memory();
        let portfolio = PortfolioState::new(7.0, 0.1);
        let market = MarketState::empty();
        let cashflow = CashflowState::empty();
        let preference = PreferenceSnapshot::default();
        {
            let household = HouseholdSnapshot::empty();
            let tax = TaxState::default();
            let horizon = TimeRange::new(ts(2026, 1), 12);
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
            assert_eq!(view.portfolio().balance_f64(), 7.0);
        }
        assert_eq!(portfolio.balance, 7.0);
    }

    #[test]
    fn cashflow_view_empty_state_yields_empty_sums() {
        use cashflow::{MfnWindow, YearMonth};
        let log = events::EventLog::in_memory();
        let e = Empties::new();
        let view = e.view(&log);
        let out = view.cashflow().sum_by_mfn(
            MfnWindow::from_origin(YearMonth::new(2026, 1).unwrap(), 6),
            |_| true,
        );
        assert_eq!(out, vec![0.0; 6]);
    }

    #[test]
    fn preference_view_empty_state_yields_none() {
        let log = events::EventLog::in_memory();
        let e = Empties::new();
        let view = e.view(&log);
        assert!(view.preference().gamma().is_none());
        assert!(view.preference().discretionary_spending_floor().is_none());
    }

    #[test]
    fn horizon_accessor_returns_runner_supplied_range() {
        let log = events::EventLog::in_memory();
        let e = Empties::new();
        let view = e.view(&log);
        let r = view.horizon();
        assert_eq!(r.start_at, ts(2026, 1));
        assert_eq!(r.len_months(), 12);
    }

    #[test]
    fn household_accessor_returns_empty_by_default() {
        let log = events::EventLog::in_memory();
        let e = Empties::new();
        let view = e.view(&log);
        assert_eq!(view.household().n_alive_members(), 0);
        assert!(view.household().id().is_none());
    }

    #[test]
    fn withdrawal_at_month_returns_none_for_empty_log() {
        let log = events::EventLog::in_memory();
        let e = Empties::new();
        let view = e.view(&log);
        assert!(view.withdrawal_at_month(0).is_none());
        assert!(view.withdrawal_at_month(5).is_none());
    }

    #[test]
    fn withdrawal_at_month_decodes_matching_envelope() {
        use crate::action::{Action, WithdrawalDecision, materialize};
        use domain::currency::{Currency, USD};
        use events::StrategyId;
        let mut log = events::EventLog::in_memory();
        let strategy_actor = Actor::System(SystemActor::Strategy(StrategyId("test".into())));
        // Emit a withdrawal at month 3 (i.e. 2026-04 if start is 2026-01).
        let w = Action::Withdrawal(WithdrawalDecision::single_account_default(
            Currency::<USD>::new(Decimal::new(100_000, 2)),
            Currency::<USD>::new(Decimal::new(50_000, 2)),
            Currency::<USD>::new(Decimal::new(25_000, 2)),
        ));
        let mut counter = 0u64;
        let env = materialize(&w, ts(2026, 4), strategy_actor, 0, &mut counter);
        log.append(env).unwrap();

        let e = Empties::new();
        let view = e.view(&log);
        let got = view.withdrawal_at_month(3).expect("withdrawal at month 3");
        assert_eq!(got.essential.amount(), Decimal::new(100_000, 2));
        // No withdrawal at month 0.
        assert!(view.withdrawal_at_month(0).is_none());
    }

    /// A month whose spending the accounts could not pay in full is read as
    /// what was paid: the logged decision less the unpaid receipt, taken off
    /// discretionary, then flexible, then essential. Other months are as
    /// decided.
    #[test]
    fn a_month_left_partly_unpaid_is_read_as_what_was_paid() {
        use crate::action::{Action, WithdrawalDecision, materialize};
        use crate::unpaid_spending::UnpaidSpending;
        use events::StrategyId;
        let mut log = events::EventLog::in_memory();
        let actor = Actor::System(SystemActor::Strategy(StrategyId("test".into())));
        let mut counter = 0u64;
        let dollars = |d: i64| Currency::<USD>::new(Decimal::from(d));
        for month in [2, 3] {
            let w = Action::Withdrawal(WithdrawalDecision::single_account_default(
                dollars(1_000),
                dollars(500),
                dollars(250),
            ));
            log.append(materialize(
                &w,
                ts(2026, month),
                actor.clone(),
                0,
                &mut counter,
            ))
            .unwrap();
        }
        // $1,000 of March's $1,750 went unpaid: all $250 of discretionary,
        // all $500 of flexible and $250 of essential. February was paid.
        log.append(
            UnpaidSpending {
                amount: dollars(1_000),
            }
            .encode(domain::id::EventId::new(), ts(2026, 3), actor),
        )
        .unwrap();

        let e = Empties::new();
        let view = e.view(&log);
        let by_month = view.collect_withdrawals_by_month();
        let paid = by_month[2].as_ref().expect("March spent");
        assert_eq!(
            (paid.essential, paid.flexible, paid.discretionary),
            (dollars(750), dollars(0), dollars(0))
        );
        assert_eq!(paid.total(), dollars(750));
        assert_eq!(view.withdrawal_at_month(2).as_ref(), Some(paid));
        let whole = by_month[1].as_ref().expect("February spent");
        assert_eq!(whole.total(), dollars(1_750));
        assert_eq!(view.withdrawal_at_month(1).as_ref(), Some(whole));
    }

    /// merrillfront-0nwa: the two withdrawal-projection paths
    /// (`withdrawal_at_month`, first-match, and `collect_withdrawals_by_month`,
    /// formerly last-write) must AGREE on a multi-`Withdrawal` month. They are
    /// unreachable today (`WithOverlay::new` rejects a `Withdrawal`-emitting
    /// component, ADR 0026 §4 / ADR 0111), so summing is deliberately not
    /// implemented; both paths
    /// instead fire the same `debug_assert!` when a second envelope lands in a
    /// month, rather than silently keeping disagreeing single envelopes.
    ///
    /// In debug builds (where tests run) both paths panic the assert; in release
    /// builds both keep the FIRST envelope (so they still agree).
    #[test]
    fn multi_withdrawal_month_paths_agree() {
        use crate::action::{Action, WithdrawalDecision, materialize};
        use domain::currency::{Currency, USD};
        use events::StrategyId;

        let strategy_actor = Actor::System(SystemActor::Strategy(StrategyId("test".into())));

        // Two DISTINCT withdrawals in the same month (month 3 = 2026-04). With
        // last-write-vs-first-match these projections would disagree about which
        // envelope survives; the fix makes them agree (first) or both assert.
        let build_log = || {
            let mut log = events::EventLog::in_memory();
            let mut counter = 0u64;
            let w_a = Action::Withdrawal(WithdrawalDecision::single_account_default(
                Currency::<USD>::new(Decimal::new(100_000, 2)),
                Currency::<USD>::new(Decimal::new(50_000, 2)),
                Currency::<USD>::new(Decimal::new(25_000, 2)),
            ));
            log.append(materialize(
                &w_a,
                ts(2026, 4),
                strategy_actor.clone(),
                0,
                &mut counter,
            ))
            .unwrap();
            let w_b = Action::Withdrawal(WithdrawalDecision::single_account_default(
                Currency::<USD>::new(Decimal::new(900_000, 2)),
                Currency::<USD>::new(Decimal::new(0, 2)),
                Currency::<USD>::new(Decimal::new(0, 2)),
            ));
            log.append(materialize(
                &w_b,
                ts(2026, 4),
                strategy_actor.clone(),
                0,
                &mut counter,
            ))
            .unwrap();
            log
        };

        if cfg!(debug_assertions) {
            // Both paths must panic the SAME `debug_assert!` — neither may
            // silently keep a single (disagreeing) envelope.
            let single = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let log = build_log();
                let e = Empties::new();
                let view = e.view(&log);
                view.withdrawal_at_month(3)
            }));
            assert!(
                single.is_err(),
                "withdrawal_at_month must debug_assert on a multi-Withdrawal month"
            );

            let bucketed = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let log = build_log();
                let e = Empties::new();
                let view = e.view(&log);
                view.collect_withdrawals_by_month()
            }));
            assert!(
                bucketed.is_err(),
                "collect_withdrawals_by_month must debug_assert on a multi-Withdrawal month"
            );
        } else {
            // Release: both keep the FIRST envelope, so they agree.
            let log = build_log();
            let e = Empties::new();
            let view = e.view(&log);
            let single = view.withdrawal_at_month(3).expect("withdrawal at month 3");
            let bucketed = view.collect_withdrawals_by_month();
            let from_bucket = bucketed[3].clone().expect("bucketed withdrawal at month 3");
            assert_eq!(single, from_bucket);
            // And it is the FIRST envelope (essential 1000.00, not 9000.00).
            assert_eq!(single.essential.amount(), Decimal::new(100_000, 2));
        }
    }

    #[test]
    fn prescribed_discretionary_by_month_projects_emitted_values() {
        use crate::action::{Action, WithdrawalDecision, materialize};
        use domain::currency::{Currency, USD};
        use events::StrategyId;
        let mut log = events::EventLog::in_memory();
        let strategy_actor = Actor::System(SystemActor::Strategy(StrategyId("test".into())));
        let mut counter = 0u64;

        // Month 2 (2026-03): no clamp — prescribed defaults to realized (250.00).
        let w2 = Action::Withdrawal(WithdrawalDecision::single_account_default(
            Currency::<USD>::new(Decimal::new(100_000, 2)), // essential 1000.00
            Currency::<USD>::new(Decimal::new(50_000, 2)),  // flex 500.00
            Currency::<USD>::new(Decimal::new(25_000, 2)),  // disc 250.00
        ));
        log.append(materialize(
            &w2,
            ts(2026, 3),
            strategy_actor.clone(),
            0,
            &mut counter,
        ))
        .unwrap();

        // Month 5 (2026-06): ceiling binds — realized discretionary 100.00 but
        // prescribed (pre-clamp) 400.00. The accessor must project prescribed,
        // NOT realized — that gap is the whole point (uvzl.11/uvzl.13).
        let w5 = Action::Withdrawal(
            WithdrawalDecision::single_account_default(
                Currency::<USD>::new(Decimal::new(200_000, 2)), // essential 2000.00
                Currency::<USD>::new(Decimal::new(30_000, 2)),  // flex 300.00
                Currency::<USD>::new(Decimal::new(10_000, 2)),  // disc realized 100.00
            )
            // prescribed (pre-clamp) 400.00 > realized 100.00
            .with_prescribed_discretionary(Currency::<USD>::new(Decimal::new(40_000, 2))),
        );
        log.append(materialize(
            &w5,
            ts(2026, 6),
            strategy_actor,
            0,
            &mut counter,
        ))
        .unwrap();

        let e = Empties::new();
        let view = e.view(&log);
        let pd = view.prescribed_discretionary_by_month();

        assert_eq!(pd.len(), 12, "vec length tracks horizon.len_months");
        assert!(
            (pd[2].expect("month 2 prescribed") - 250.0).abs() < 1e-6,
            "month 2 prescribed == realized 250.00, got {:?}",
            pd[2]
        );
        assert!(
            (pd[5].expect("month 5 prescribed") - 400.0).abs() < 1e-6,
            "month 5 prescribed == pre-clamp 400.00 (not realized 100.00), got {:?}",
            pd[5]
        );
        for (m, v) in pd.iter().enumerate() {
            if m != 2 && m != 5 {
                assert!(v.is_none(), "expected None at month {m}, got {v:?}");
            }
        }
    }

    #[test]
    fn allocation_at_month_returns_none_for_empty_log() {
        let log = events::EventLog::in_memory();
        let e = Empties::new();
        let view = e.view(&log);
        assert!(view.allocation_at_month(0).is_none());
        assert!(view.allocation_at_month(5).is_none());
    }

    #[test]
    fn allocation_at_month_decodes_matching_envelope() {
        use crate::action::{Action, AllocationDecision, materialize};
        use events::StrategyId;
        let mut log = events::EventLog::in_memory();
        let strategy_actor = Actor::System(SystemActor::Strategy(StrategyId("test".into())));
        // Emit an allocation at turn 0 (2026-01).
        let alloc = Action::Allocation(AllocationDecision {
            stock_fraction: 0.64,
            per_account: std::collections::BTreeMap::new(),
        });
        let mut counter = 0u64;
        let env = materialize(&alloc, ts(2026, 1), strategy_actor, 0, &mut counter);
        log.append(env).unwrap();

        let e = Empties::new();
        let view = e.view(&log);
        let got = view.allocation_at_month(0).expect("allocation at month 0");
        assert!(
            (got - 0.64_f32).abs() < 1e-6,
            "expected stock_fraction=0.64, got {got}"
        );
        // No allocation at month 1.
        assert!(view.allocation_at_month(1).is_none());
    }

    /// j515.1 copy-elision regression: a `cashflow()` built from a PREBUILT
    /// price-level series (the per-turn hot path, now BORROWED rather than
    /// cloned) must compose byte-identically to feeding the SAME map straight
    /// into the borrowing constructor `with_fx_and_price_level_per_month`. This
    /// pins the elision as value-preserving — if the restructure ever diverged
    /// from "pass `&series` through unchanged", the sums would differ here.
    #[test]
    fn cashflow_prebuilt_series_borrow_matches_direct_construction() {
        use cashflow::{MfnWindow, YearMonth};
        // A market with a realized SYNTH_CADUSD leg so the FX + price-level arm
        // (the one calling `with_fx_and_price_level_per_month`) is taken.
        let mut log = events::EventLog::in_memory();
        log.append(returns_envelope(
            "SYNTH_CADUSD",
            ts(2026, 1),
            Decimal::new(137, 2),
        ))
        .unwrap();
        let market = MarketState::from_log(&log);

        // A non-degenerate prebuilt price-level series (months 2026-01..2027-12).
        let mut pl_map: std::collections::BTreeMap<YearMonth, Decimal> =
            std::collections::BTreeMap::new();
        let mut p = Decimal::ONE;
        for k in 0..24u32 {
            let ym = YearMonth::new(2026, 1).unwrap().add_months(k as usize);
            p += Decimal::new(2, 3); // +0.002 each month
            pl_map.insert(ym, p);
        }
        let pl_fallback = p;

        let portfolio = PortfolioState::default();
        let cashflow = CashflowState::empty();
        let preference = PreferenceSnapshot::default();
        let household = HouseholdSnapshot::empty();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 24);
        let view = SimView::new(
            &log,
            &portfolio,
            &market,
            &cashflow,
            &preference,
            &household,
            &tax,
            &horizon,
        )
        .with_price_level_series(Some((pl_map.clone(), pl_fallback)));

        let window = MfnWindow::from_origin(YearMonth::new(2026, 1).unwrap(), 24);
        let via_view = view.cashflow().sum_by_mfn(window, |_| true);

        // Reference: build the composed view directly from the SAME map, exactly
        // as the (Some, Some) arm does (flat FX expressed as a single-entry
        // fallback over an empty per-month FX map).
        let fx_map = std::collections::BTreeMap::new();
        let observed_at = market
            .projection
            .latest_at(&Symbol::new("SYNTH_CADUSD"))
            .unwrap_or(horizon.start_at);
        let direct = CashflowView::with_fx_and_price_level_per_month(
            &cashflow,
            &fx_map,
            Decimal::new(137, 2),
            observed_at,
            std::borrow::Cow::Borrowed(&pl_map),
            pl_fallback,
        )
        .sum_by_mfn(window, |_| true);

        assert_eq!(
            via_view, direct,
            "borrowed prebuilt-series cashflow() must equal direct construction"
        );
    }

    /// Local-dev micro-bench (run with
    /// `cargo test -p sim --release cashflow_clone_elision_timing -- --ignored --nocapture`).
    /// Isolates the j515.1 seam: an empty `CashflowState` (so `sum_by_mfn` does
    /// no flow work) with a LARGE prebuilt price-level series, hit many times —
    /// the only cost is the per-call handling of that series, i.e. exactly the
    /// BTreeMap clone the fix elides. Prints ns/call so a before/after diff is
    /// directly visible without criterion machinery. `#[ignore]` so it never
    /// runs in the normal suite.
    #[test]
    #[ignore = "local-dev timing harness; run with --ignored --release"]
    fn cashflow_clone_elision_timing() {
        use cashflow::{MfnWindow, YearMonth};
        use std::time::Instant;

        let mut log = events::EventLog::in_memory();
        log.append(returns_envelope(
            "SYNTH_CADUSD",
            ts(2026, 1),
            Decimal::new(137, 2),
        ))
        .unwrap();
        let market = MarketState::from_log(&log);

        // 720-month series — the full v3.0.0 horizon, where the per-call clone
        // is largest.
        const HORIZON: u32 = 720;
        let mut pl_map: std::collections::BTreeMap<YearMonth, Decimal> =
            std::collections::BTreeMap::new();
        let mut p = Decimal::ONE;
        for k in 0..HORIZON {
            let ym = YearMonth::new(2026, 1).unwrap().add_months(k as usize);
            p += Decimal::new(2, 4);
            pl_map.insert(ym, p);
        }
        let pl_fallback = p;

        let portfolio = PortfolioState::default();
        let cashflow = CashflowState::empty();
        let preference = PreferenceSnapshot::default();
        let household = HouseholdSnapshot::empty();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), HORIZON);
        let view = SimView::new(
            &log,
            &portfolio,
            &market,
            &cashflow,
            &preference,
            &household,
            &tax,
            &horizon,
        )
        .with_price_level_series(Some((pl_map, pl_fallback)));

        let window = MfnWindow::from_origin(YearMonth::new(2026, 1).unwrap(), 1);
        const ITERS: u32 = 200_000;
        // Warm up.
        let mut acc = 0.0f64;
        for _ in 0..1_000 {
            acc += view.cashflow().sum_by_mfn(window, |_| true).len() as f64;
        }
        let t0 = Instant::now();
        for _ in 0..ITERS {
            // `std::hint::black_box` to keep the call (and its view) from being
            // optimized away.
            let v = std::hint::black_box(view.cashflow());
            acc += v.sum_by_mfn(window, |_| true).len() as f64;
        }
        let elapsed = t0.elapsed();
        let ns_per_call = elapsed.as_nanos() as f64 / ITERS as f64;
        println!(
            "cashflow() x{ITERS} over a {HORIZON}-month prebuilt series: \
             {:.3} ms total, {ns_per_call:.1} ns/call (acc={acc})",
            elapsed.as_secs_f64() * 1e3
        );
    }
}
