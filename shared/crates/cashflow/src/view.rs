//! `CashflowView` — typed read facade over `CashflowState`.
//!
//! Exposed via `SimView::cashflow()` after Phase 2a Task 6. Per design
//! D4: the view layer stays general — strategies (TPAW, SPAW, …) define
//! their own `*CashflowProjection` types in their own crates and build
//! them from `sum_by_mfn` queries here.

use crate::facet::{CurrencyFacet, PathDependenceFacet};
use crate::schedule::{CashflowSchedule, RealizedCashflow, YearMonth};
use crate::state::CashflowState;
use domain::currency::{CAD, Currency, ExchangeRate, USD, convert};
use rust_decimal::prelude::ToPrimitive;
use std::borrow::Cow;

/// Window in months-from-now coordinates. `start_mfn=0`, `len=N` reads
/// the next N months starting at `origin`. The `origin` is the
/// view's MFN-0 reference (typically the runner's plan-start year-month).
#[derive(Debug, Clone, Copy)]
pub struct MfnWindow {
    pub start_mfn: usize,
    pub len: usize,
    pub origin: YearMonth,
}

impl MfnWindow {
    pub fn from_origin(origin: YearMonth, len: usize) -> Self {
        Self {
            start_mfn: 0,
            len,
            origin,
        }
    }
}

pub struct CashflowView<'a> {
    /// Explicit source/forecast occurrence prices, when supplied by the shared
    /// nominal engine. No missing-month fallback or terminal-FX repricing.
    valuations: Option<
        Cow<'a, std::collections::BTreeMap<YearMonth, crate::accounting::CashflowValuation>>,
    >,
    state: &'a CashflowState,
    /// Realized path FX rate for converting `CurrencyFacet::Cad` flows into
    /// the USD numéraire at the ledger boundary (bead 1th / ADR 0054).
    /// `None` ⇒ parity (1 CAD = 1 USD), the v2.0.0 behavior — so a view
    /// built without an FX rate sums byte-identically to before. When
    /// `Some`, the rate is the path-realized CAD→USD multiplier derived
    /// from `SYNTH_CADUSD` (i.e. `1 / cad_usd_level`, since the level is
    /// USD/CAD). USD-tagged flows are never touched.
    ///
    /// In a [`with_fx`](Self::with_fx) (per-turn / flat) view this is the
    /// single realized rate. In a [`with_fx_per_month`](Self::with_fx_per_month)
    /// (whole-horizon / scoring) view it is the FALLBACK rate for months not
    /// present in `cad_to_usd_by_month`.
    cad_to_usd: Option<ExchangeRate<CAD, USD>>,
    /// Per-month CAD→USD rates (merrillfront-a9dj fix): when present, a
    /// `CurrencyFacet::Cad` flow is converted at the rate realized in ITS OWN
    /// month, not the single `cad_to_usd` scalar. This closes the
    /// funding-vs-scoring inconsistency: the strategy funds month-m essentials
    /// at month m's realized rate (a per-turn flat view whose latest == rate_m),
    /// so the scorer — reading the whole horizon at once — must value each month
    /// at the same realized rate rather than collapsing the series to the
    /// terminal rate (the old `latest()`-only bug). `None` ⇒ use the flat
    /// `cad_to_usd` for every month (per-turn views; byte-identical to before).
    /// Months absent from the map fall back to `cad_to_usd`.
    cad_to_usd_by_month: Option<std::collections::BTreeMap<YearMonth, ExchangeRate<CAD, USD>>>,
    /// Per-month price level for deflating NOMINAL-tagged flows (the annuity
    /// payout) to t0-real at read time (merrillfront-ia0j / ADR 0064). This is
    /// the inflation-axis analogue of [`Self::cad_to_usd_by_month`]: where the
    /// FX series converts a CAD flow to the USD numéraire at its month's
    /// realized rate, this series converts a NOMINAL flow to real-t0 dollars by
    /// dividing by its month's price level `P(m)` (`P(0)=1`, realized behind /
    /// expected ahead — built by the runner exactly like the FX series).
    ///
    /// `None` ⇒ no deflation (every flow passes at face value), the
    /// pre-ia0j behavior — so a view built WITHOUT a price-level series sums
    /// byte-identically to before. Months absent from the map fall back to
    /// [`Self::price_level_fallback`]. Consumed by [`Self::amount_in_usd_f64`]
    /// (Task 5): a `PathDependenceFacet::Nominal` flow is divided by `P(m)` here.
    ///
    /// **`Cow` — two provenances (j515.5).** The price-level series reaches a
    /// view from two places with DIFFERENT lifetimes, so it is held as a
    /// `Cow<'a, _>` rather than an owned map (the old shape, which deep-cloned
    /// the caller's map per turn) or a bare `&'a` (which can't express the
    /// owned arm):
    ///   - `Cow::Borrowed` — the runner-prebuilt `SimView::price_level_series`
    ///     (the per-turn HOT PATH): borrowed straight through, zero-copy, so
    ///     the O(turns²) deep clone is gone.
    ///   - `Cow::Owned` — the log-fold series built inside the `cashflow()` /
    ///     `cashflow_scored()` accessor (the scoring path, once per path): its
    ///     owner has nowhere to live as long as the returned view, so the map
    ///     is MOVED into the view by value. No clone on either arm.
    ///
    /// A future simplify pass must NOT collapse this back to `&'a BTreeMap`:
    /// the owned arm would dangle.
    price_level_by_month:
        Option<Cow<'a, std::collections::BTreeMap<YearMonth, rust_decimal::Decimal>>>,
    /// Fallback price level for months absent from [`Self::price_level_by_month`]
    /// — the expected-inflation tail's anchor, analogous to the flat
    /// [`Self::cad_to_usd`] fallback rate. Identity (`1.0`) ⇒ no deflation for
    /// uncovered months. Defaults to `Decimal::ONE` in every constructor that
    /// does not take a price-level series, so absent ⇒ byte-identical (even a
    /// `Nominal` flow divides by 1.0 → unchanged).
    price_level_fallback: rust_decimal::Decimal,
    /// Per-year effective earned-income tax rate (ADR 0079; tk `nqm89s`).
    /// `Some(year → rate)` ⇒ the income accessors return earned income NET of
    /// `earned × rate`, so the strategy / NPV / credit / scorer all read
    /// take-home pay (the annual settlement debits only the investment-tax
    /// remainder). `None` ⇒ no withholding, byte-identical to pre-0079 — every
    /// constructor defaults to `None`, so a plan run without the rate table (or
    /// with frictionless / pre-tax evaluation) does not churn.
    ///
    /// Borrowed from the runner-owned table, which is path-independent (earned
    /// income is deterministic) and built once before the Monte-Carlo loop.
    /// A year absent from the map reads as rate 0 (no earned income that year).
    withholding_rate_by_year: Option<&'a std::collections::BTreeMap<i32, f64>>,
}

impl<'a> CashflowView<'a> {
    /// Build a view with NO FX conversion — CAD and USD flows are summed at
    /// face value (parity). This is the v2.0.0 behavior; used where no path
    /// FX rate is available (e.g. plan-time projections) and by every
    /// existing caller, so goldens stay byte-identical.
    pub fn new(state: &'a CashflowState) -> Self {
        Self {
            state,
            valuations: None,
            cad_to_usd: None,
            cad_to_usd_by_month: None,
            price_level_by_month: None,
            price_level_fallback: rust_decimal::Decimal::ONE,
            withholding_rate_by_year: None,
        }
    }

    /// Build a view that converts `CurrencyFacet::Cad` flows into USD at the
    /// realized path FX rate (bead 1th / ADR 0054). `cad_usd_level` is the
    /// path's `SYNTH_CADUSD` level (USD/CAD — value of one USD in CAD), as
    /// read from `MarketState::latest(SYNTH_CADUSD)`. The CAD→USD multiplier
    /// is its reciprocal. A level of `1.0` reproduces [`Self::new`] exactly
    /// (parity → byte-identical), so default-USD plans don't churn.
    ///
    /// `observed_at` tags the `ExchangeRate` for audit; it does not affect
    /// the converted amount.
    pub fn with_fx(
        state: &'a CashflowState,
        cad_usd_level: rust_decimal::Decimal,
        observed_at: domain::time::Timestamp,
    ) -> Self {
        // CAD→USD = 1 / (USD/CAD level). Guard a zero/garbage level (would
        // never occur from the vendored series, but be total): fall back to
        // no conversion rather than divide-by-zero.
        let cad_to_usd = if cad_usd_level.is_zero() {
            None
        } else {
            let rate = rust_decimal::Decimal::ONE / cad_usd_level;
            Some(ExchangeRate::<CAD, USD>::new(rate, observed_at))
        };
        Self {
            state,
            valuations: None,
            cad_to_usd,
            cad_to_usd_by_month: None,
            price_level_by_month: None,
            price_level_fallback: rust_decimal::Decimal::ONE,
            withholding_rate_by_year: None,
        }
    }

    /// Build a view that converts each `CurrencyFacet::Cad` flow at the rate
    /// realized in ITS OWN month (merrillfront-a9dj). `levels_by_month` maps a
    /// `YearMonth` to that month's realized `SYNTH_CADUSD` level (USD/CAD); the
    /// stored CAD→USD multiplier is its reciprocal. `fallback_level` covers
    /// months absent from the map (e.g. pre-coverage), mirroring
    /// [`with_fx`](Self::with_fx)'s single-rate semantics for those months.
    ///
    /// This is the SCORING-side constructor: the scorer reads the whole horizon
    /// at once, so it must value each month at the rate that month was funded
    /// at, rather than collapsing the realized FX series to the terminal rate
    /// (the `latest()`-only bug). A per-TURN consumer (the strategy) keeps using
    /// [`with_fx`](Self::with_fx): its window is a single month, and its view's
    /// latest IS that month's rate, so the flat form is already per-month-correct
    /// for it.
    ///
    /// A degenerate map (all levels equal, or matching `fallback_level`)
    /// reproduces [`with_fx`](Self::with_fx) exactly — so a constant-FX / USD
    /// path stays byte-identical.
    pub fn with_fx_per_month(
        state: &'a CashflowState,
        levels_by_month: &std::collections::BTreeMap<YearMonth, rust_decimal::Decimal>,
        fallback_level: rust_decimal::Decimal,
        observed_at: domain::time::Timestamp,
    ) -> Self {
        let to_rate = |level: rust_decimal::Decimal| -> Option<ExchangeRate<CAD, USD>> {
            if level.is_zero() {
                None
            } else {
                Some(ExchangeRate::<CAD, USD>::new(
                    rust_decimal::Decimal::ONE / level,
                    observed_at,
                ))
            }
        };
        let by_month: std::collections::BTreeMap<YearMonth, ExchangeRate<CAD, USD>> =
            levels_by_month
                .iter()
                .filter_map(|(ym, level)| to_rate(*level).map(|r| (*ym, r)))
                .collect();
        Self {
            state,
            valuations: None,
            cad_to_usd: to_rate(fallback_level),
            cad_to_usd_by_month: Some(by_month),
            price_level_by_month: None,
            price_level_fallback: rust_decimal::Decimal::ONE,
            withholding_rate_by_year: None,
        }
    }

    /// SCORING/STRATEGY constructor that composes per-month FX **and** a
    /// per-month price level (merrillfront-ia0j / ADR 0064). A scoring view
    /// needs BOTH axes: convert each `CurrencyFacet::Cad` flow at its month's
    /// realized FX rate (the `with_fx_per_month` job), and deflate each
    /// NOMINAL-tagged flow (the annuity payout) by its month's price level
    /// `P(m)`. The FX arguments are exactly those of
    /// [`with_fx_per_month`](Self::with_fx_per_month); the two new arguments
    /// supply the price-level series:
    ///
    /// - `price_levels_by_month` — `YearMonth → P(m)` (`P(0)=1`); realized
    ///   behind, expected ahead, built by the runner like the FX series.
    /// - `price_level_fallback` — the level used for months absent from the
    ///   map (the expected-inflation tail's anchor). `Decimal::ONE` ⇒ no
    ///   deflation for uncovered months.
    ///
    /// **Task 4 stores both only; the read-time deflation is Task 5.** A
    /// degenerate price-level series (all `1.0` + fallback `1.0`) reproduces
    /// the FX-only [`with_fx_per_month`](Self::with_fx_per_month) view exactly,
    /// and an all-`1.0` FX + price-level series reproduces [`new`](Self::new) —
    /// so a USD / no-inflation path stays byte-identical.
    pub fn with_fx_and_price_level_per_month(
        state: &'a CashflowState,
        levels_by_month: &std::collections::BTreeMap<YearMonth, rust_decimal::Decimal>,
        fallback_level: rust_decimal::Decimal,
        observed_at: domain::time::Timestamp,
        price_levels_by_month: Cow<
            'a,
            std::collections::BTreeMap<YearMonth, rust_decimal::Decimal>,
        >,
        price_level_fallback: rust_decimal::Decimal,
    ) -> Self {
        // FX param stays `&` (it is consumed by the reciprocal-derive into the
        // owned `cad_to_usd_by_month`). The price-level series is carried by
        // `Cow` (j515.5): `Borrowed` for the prebuilt hot path, `Owned` for the
        // log-fold — stored directly, no per-turn clone.
        let mut view = Self::with_fx_per_month(state, levels_by_month, fallback_level, observed_at);
        view.price_level_by_month = Some(price_levels_by_month);
        view.price_level_fallback = price_level_fallback;
        view
    }

    /// STRATEGY (per-turn) / general constructor for a price-level series with
    /// **no** FX conversion — the inflation-axis analogue of
    /// [`with_fx_per_month`](Self::with_fx_per_month) (merrillfront-ia0j / ADR
    /// 0064). Stores `price_levels_by_month` (`YearMonth → P(m)`, `P(0)=1`,
    /// realized behind / expected ahead) plus a `price_level_fallback` for
    /// uncovered months; FX stays at parity (CAD == USD).
    ///
    /// Use [`with_fx_and_price_level_per_month`](Self::with_fx_and_price_level_per_month)
    /// when the view must ALSO convert CAD flows per-month. **Task 4 stores
    /// only; the read-time deflation is Task 5**, so a view built with this
    /// (even a non-degenerate map) sums byte-identically to [`new`](Self::new)
    /// until Task 5 wires the consumption.
    pub fn with_price_level_per_month(
        state: &'a CashflowState,
        price_levels_by_month: Cow<
            'a,
            std::collections::BTreeMap<YearMonth, rust_decimal::Decimal>,
        >,
        price_level_fallback: rust_decimal::Decimal,
    ) -> Self {
        // `Cow` price-level series (j515.5): `Borrowed` for the prebuilt hot
        // path, `Owned` for the log-fold — stored directly, no per-turn clone.
        Self {
            state,
            valuations: None,
            cad_to_usd: None,
            cad_to_usd_by_month: None,
            price_level_by_month: Some(price_levels_by_month),
            price_level_fallback,
            withholding_rate_by_year: None,
        }
    }

    /// Use one occurrence-price contract for cash budgets, withholding and tax
    /// input assembly. The map must include every month the caller reads;
    /// forecast assumptions are supplied explicitly, never invented here.
    pub fn with_valuations(
        mut self,
        valuations: Cow<
            'a,
            std::collections::BTreeMap<YearMonth, crate::accounting::CashflowValuation>,
        >,
    ) -> Self {
        self.valuations = Some(valuations);
        self
    }

    /// Attach the per-year earned-income withholding-rate table (ADR 0079).
    /// Builder style; default (unset) is `None` → no withholding, byte-identical
    /// to pre-0079. The income accessors then return earned income net of
    /// `earned × rate_year`. The table is runner-owned and path-independent, so
    /// the same reference threads into every per-turn and scoring view.
    pub fn with_withholding_rates(
        mut self,
        rates: &'a std::collections::BTreeMap<i32, f64>,
    ) -> Self {
        self.withholding_rate_by_year = Some(rates);
        self
    }

    /// The earned-income tax withheld from `earned_usd` (already USD) in the
    /// month `ym` — `earned_usd × rate(year(ym))`, or `0.0` when no table is
    /// attached or the year carries no rate. The amount the income accessors
    /// subtract from the gross income sum so consumers read take-home pay.
    #[inline]
    fn withholding_at(&self, earned_usd: f64, ym: YearMonth) -> f64 {
        match self.withholding_rate_by_year {
            None => 0.0,
            Some(table) => earned_usd * table.get(&ym.year()).copied().unwrap_or(0.0),
        }
    }

    pub fn schedule(&self) -> &CashflowSchedule {
        &self.state.schedule
    }

    /// Convert one realized flow's amount to USD f64, applying the path FX
    /// rate to `CurrencyFacet::Cad` flows, THEN deflating
    /// `PathDependenceFacet::Nominal` flows by the price level at `ym`. USD flows
    /// (and all flows when no FX rate is set) pass through the FX step unchanged,
    /// and `Independent` flows pass through the deflation step unchanged — so
    /// this is identity in the default-USD / no-inflation case (byte-identical to
    /// the pre-1th sum). The two conversions are orthogonal axes on the same read
    /// seam (ADR 0064): FX → USD numéraire, then price level → real-t0 dollars.
    fn amount_in_usd_f64(&self, f: &RealizedCashflow, ym: YearMonth) -> f64 {
        if let Some(prices) = &self.valuations {
            return prices
                .get(&ym)
                .unwrap_or_else(|| panic!(
                    "missing occurrence valuation for cashflow at {ym:?}; supplied calendar {:?} through {:?}",
                    prices.keys().next(), prices.keys().next_back()
                ))
                .real_usd(f.amount.amount(), &f.facets)
                .to_f64()
                .expect("cashflow must be representable");
        }
        let usd = self.fx_to_usd_f64(f, ym);
        // Inflation deflation (the FX-seam analogue, ADR 0064): a NOMINAL-tagged
        // flow (the annuity payout) is divided by its month's price level `P(m)`
        // to read as real-t0 dollars. `Independent` flows pass through unchanged.
        if f.facets.path_dependence == PathDependenceFacet::Nominal {
            self.deflate_nominal(usd, ym)
        } else {
            usd
        }
    }

    /// The FX step of [`Self::amount_in_usd_f64`]: one flow's amount as USD
    /// f64 at `ym`'s rate, no deflation. Split out (mjyq) so the batched read
    /// can skip it for flows whose value the state's read cache pre-computed
    /// (USD-tagged: face value, rate-independent) while CAD-tagged flows keep
    /// this exact per-read Decimal conversion.
    fn fx_to_usd_f64(&self, f: &RealizedCashflow, ym: YearMonth) -> f64 {
        // Per-month rate (scoring view) takes precedence over the flat rate;
        // a month absent from the map falls back to the flat `cad_to_usd`. A
        // flat (per-turn) view has `cad_to_usd_by_month == None`, so this is
        // byte-identical to the pre-a9dj single-rate path.
        let rate = match &self.cad_to_usd_by_month {
            Some(by_month) => by_month.get(&ym).copied().or(self.cad_to_usd),
            None => self.cad_to_usd,
        };
        match (f.facets.currency, rate) {
            // CAD flow + a path rate → convert via the domain primitive.
            (CurrencyFacet::Cad, Some(rate)) => {
                let cad = Currency::<CAD>::new(f.amount.amount());
                convert(cad, rate).to_f64_lossy()
            }
            // USD flow, or CAD flow with no rate (parity): face value.
            _ => f.amount.to_f64_lossy(),
        }
    }

    /// The deflation step of [`Self::amount_in_usd_f64`], applied to
    /// `Nominal`-tagged flows only. When `price_level_by_month` is `None`
    /// (per-turn views with no series) the fallback is `Decimal::ONE`, so even
    /// a `Nominal` flow divides by 1.0 → unchanged ⇒ those views stay
    /// byte-identical; only the series-bearing views (strategy / fold /
    /// scoring) deflate.
    fn deflate_nominal(&self, usd: f64, ym: YearMonth) -> f64 {
        let p = self
            .price_level_by_month
            .as_deref()
            .and_then(|by_month| by_month.get(&ym).copied())
            .unwrap_or(self.price_level_fallback);
        let p_f64 = p.to_f64().unwrap_or(1.0);
        if p_f64 > 0.0 { usd / p_f64 } else { usd }
    }

    /// Sum amounts per-month over `window`, including only flows matching
    /// `predicate`. Returns `Vec<f64>` of length `window.len`. Months
    /// with no matching flows produce 0.0.
    ///
    /// Each flow is converted to the USD numéraire via
    /// [`Self::amount_in_usd_f64`] before summing — so a `Cad`-tagged flow
    /// contributes its path-FX-converted USD value (bead 1th). With no FX
    /// rate / USD tags this is the pre-1th face-value sum, byte-identical.
    ///
    /// `f64` per ADR 0006: past the View boundary, into the hot path.
    /// The `Decimal -> f64` conversion is lossy in principle but
    /// monetary amounts under TPAW's scale are well within f64's exact
    /// integer range; the lossiness materializes only for sub-cent
    /// precision, which TPAW does not exercise.
    pub fn sum_by_mfn(
        &self,
        window: MfnWindow,
        predicate: impl Fn(&RealizedCashflow) -> bool,
    ) -> Vec<f64> {
        (0..window.len)
            .map(|offset| {
                let ym = window.origin.add_months(window.start_mfn + offset);
                self.state
                    .schedule
                    .flows_at(ym)
                    .iter()
                    .filter(|f| predicate(f))
                    .map(|f| self.amount_in_usd_f64(f, ym))
                    .sum()
            })
            .collect()
    }

    /// Per-month sum of flows tagged `CategoryFacet::Essential`. Used by
    /// the scoring layer to measure essential shortfall against the plan's
    /// own per-month expense schedule, rather than a preference field.
    pub fn essential_per_month(&self, window: MfnWindow) -> Vec<f64> {
        self.sum_by_mfn(window, |f| f.is_essential())
    }

    /// Per-month sum of flows tagged `CategoryFacet::Discretionary` (a.k.a.
    /// "flexible" in the strategy layer's vocabulary swap). Used by the
    /// scoring layer to compute `flex_shortfall` = Σ_t max(0, target - realized).
    pub fn flex_per_month(&self, window: MfnWindow) -> Vec<f64> {
        self.sum_by_mfn(window, |f| f.is_flex())
    }

    /// Per-month NET INCOME over `window` — the shared income accessor the
    /// strategy layer will read live (v3.0.0 cashflow→score seam). Sums every
    /// inflow (`Direction::In`) that is NOT a future-savings reclassification,
    /// using the SAME predicate the TPAW projection applies for its
    /// `income_by_mfn` array (`is_income_not_savings`,
    /// `strategy/src/tpaw/cashflow.rs`). Routed through [`Self::sum_by_mfn`] so
    /// `CurrencyFacet::Cad` flows convert at the path FX rate exactly like the
    /// frozen projection's income (bead 1th) — the two are byte-identical on a
    /// hazard-free log over the same window.
    ///
    /// PASS 2 will switch TPAW/SPAW from the frozen construction-time
    /// `income_by_mfn` array onto this LIVE accessor so a sampler-emitted
    /// income change (a stopped salary, a started EI / CPP-D stream) reaches
    /// the withdrawal decision. Adding it here (a pure read) is byte-identical;
    /// the behavior change is gated entirely on the PASS-2 strategy swap.
    pub fn net_income_at_mfn(&self, window: MfnWindow) -> Vec<f64> {
        let gross = self.sum_by_mfn(window, |f| f.is_income_not_savings());
        // No withholding table ⇒ gross is take-home (byte-identical to pre-0079).
        if self.withholding_rate_by_year.is_none() {
            return gross;
        }
        // ADR 0079: net earned income of its estimated tax. Earned income is a
        // subset of income, so `gross − earned × rate` ≤ gross; CPP / EI /
        // pension / investment income passes gross (settled from the portfolio).
        let earned = self.sum_by_mfn(window, |f| f.is_earned_income());
        gross
            .iter()
            .zip(earned.iter())
            .enumerate()
            .map(|(offset, (&g, &e))| {
                let ym = window.origin.add_months(window.start_mfn + offset);
                g - self.withholding_at(e, ym)
            })
            .collect()
    }

    /// One-pass batch of the three live per-month accessors over `window`,
    /// writing month `offset`'s sums into `income[offset]` /
    /// `essential[offset]` / `flex[offset]`.
    ///
    /// **Bitwise-equal to the three separate reads** ([`Self::net_income_at_mfn`],
    /// [`Self::essential_per_month`], [`Self::flex_per_month`]): each
    /// accumulator applies its accessor's exact predicate and adds the SAME
    /// [`Self::amount_in_usd_f64`] conversion in the same in-month flow order,
    /// starting from `0.0` — the same fold `Iterator::sum` performs. A flow
    /// matching several predicates (e.g. an `In`-direction Essential stream)
    /// is converted ONCE and added to each matching accumulator; the separate
    /// reads convert it once *per accessor* to the identical value, so the
    /// sums don't move.
    ///
    /// This is the hot-path shape for the ADR 0055/0063 path-aware suffix
    /// rebuild, which reads all three accessors for EVERY remaining month —
    /// every turn on a household whose CAD flows reprice at the per-turn FX
    /// rate. Batching replaces `3 × (N − m)` window allocations, schedule
    /// lookups and flow iterations per turn with one lookup + one iteration
    /// per month and zero allocations (caller-owned slices).
    ///
    /// Each output slice must be at least `window.len` long; only
    /// `[..window.len]` is written.
    pub fn income_essential_flex_by_mfn(
        &self,
        window: MfnWindow,
        income: &mut [f64],
        essential: &mut [f64],
        flex: &mut [f64],
    ) {
        assert!(
            income.len() >= window.len && essential.len() >= window.len && flex.len() >= window.len,
            "output slices shorter than window ({} months)",
            window.len
        );
        for offset in 0..window.len {
            let ym = window.origin.add_months(window.start_mfn + offset);
            // `-0.0`: `Iterator::sum::<f64>()` folds from NEGATIVE zero (the
            // true IEEE additive identity), so a month with no matching flow
            // reads as `-0.0` from the separate accessors — and consumers
            // bit-compare these reads (the ADR 0055/0063 dirty guard
            // normalizes ±0.0, but the bitwise-equality contract here is
            // unconditional). Seeding `+0.0` was the one observable
            // difference (caught by `batched_triple_equals_separate_reads_bitwise`).
            let (mut inc_sum, mut ess_sum, mut flex_sum, mut earned_sum) =
                (-0.0f64, -0.0f64, -0.0f64, -0.0f64);
            let flows = self.state.schedule.flows_at(ym);
            // The state's per-flow read cache (mjyq): classification bits +
            // a pre-converted f64 for USD-tagged flows, index-aligned with
            // `flows`. The cached value is the exact pure conversion
            // `amount_in_usd_f64`'s face-value arm performs, so consuming it
            // preserves the bitwise contract above; CAD-tagged flows cache
            // `None` and take the live per-month Decimal conversion.
            let classified = self.state.classified_at(ym);
            debug_assert_eq!(
                flows.len(),
                classified.len(),
                "read cache out of sync with schedule at {ym:?} — was \
                 `CashflowState::schedule` mutated without a fold?"
            );
            for (f, c) in flows.iter().zip(classified) {
                if !(c.is_income || c.is_essential || c.is_flex || c.is_earned) {
                    continue;
                }
                let usd = if self.valuations.is_some() {
                    self.amount_in_usd_f64(f, ym)
                } else {
                    let base = match c.usd_f64 {
                        Some(v) => v,
                        None => self.fx_to_usd_f64(f, ym),
                    };
                    if c.is_nominal {
                        self.deflate_nominal(base, ym)
                    } else {
                        base
                    }
                };
                if c.is_income {
                    inc_sum += usd;
                }
                if c.is_essential {
                    ess_sum += usd;
                }
                if c.is_flex {
                    flex_sum += usd;
                }
                if c.is_earned {
                    earned_sum += usd;
                }
            }
            // ADR 0079: income is read net of earned-income withholding. The
            // subtraction is `inc_sum − earned_sum × rate`; with no table
            // attached `withholding_at` returns 0.0 and `inc_sum − 0.0` is
            // bitwise-identical to `inc_sum` (preserving the ±0.0 contract).
            income[offset] = inc_sum - self.withholding_at(earned_sum, ym);
            essential[offset] = ess_sum;
            flex[offset] = flex_sum;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::codec::encode;
    use crate::event::CashflowEvent;
    use crate::facet::{CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet};
    use domain::currency::{Currency, USD};
    use domain::id::{EventId, MemberId};
    use domain::time::{Date, Timestamp};
    use events::{Actor, EventLog, SamplerId, SystemActor};
    use rust_decimal::Decimal;

    fn actor() -> Actor {
        Actor::System(SystemActor::Sampler(SamplerId("test".into())))
    }

    fn facet_bag(cat: CategoryFacet) -> FacetBag {
        let tax = match cat {
            CategoryFacet::Income => TaxFacet::EmploymentSalary,
            _ => TaxFacet::TaxFree,
        };
        FacetBag {
            category: cat,
            path_dependence: PathDependenceFacet::Independent,
            tax,
            social_insurance: crate::facet::SocialInsuranceFacet::None,
            currency: crate::facet::CurrencyFacet::Usd,
        }
    }

    #[test]
    fn empty_state_sum_is_all_zero() {
        let state = CashflowState::empty();
        let v = CashflowView::new(&state);
        let out = v.sum_by_mfn(
            MfnWindow::from_origin(YearMonth::new(2026, 1).unwrap(), 12),
            |_| true,
        );
        assert_eq!(out, vec![0.0; 12]);
    }

    #[test]
    fn sum_by_mfn_picks_up_one_shot_flow() {
        let mut log = EventLog::in_memory();
        let d = Date::from_ymd(2026, 3, 1).unwrap();
        let t = Timestamp::from_date(d);
        let ev = CashflowEvent::IncomeObserved {
            id: "x".into(),
            category: "wages".into(),
            member: MemberId::new(),
            amount: Currency::<USD>::new(Decimal::new(100_000, 2)),
            at: d,
            facets: facet_bag(CategoryFacet::Income),
        };
        log.append(encode(&ev, EventId::new(), t, t, actor()))
            .unwrap();
        let state = CashflowState::from_log(&log);
        let v = CashflowView::new(&state);
        let out = v.sum_by_mfn(
            MfnWindow::from_origin(YearMonth::new(2026, 1).unwrap(), 6),
            |_| true,
        );
        // MFN 0 = Jan 2026, MFN 2 = Mar 2026.
        assert_eq!(out, vec![0.0, 0.0, 1000.0, 0.0, 0.0, 0.0]);
    }

    #[test]
    fn predicate_filters_by_category() {
        let mut log = EventLog::in_memory();
        let d = Date::from_ymd(2026, 1, 1).unwrap();
        let t = Timestamp::from_date(d);
        let inc = CashflowEvent::IncomeObserved {
            id: "wages".into(),
            category: "wages".into(),
            member: MemberId::new(),
            amount: Currency::<USD>::new(Decimal::new(500_000, 2)),
            at: d,
            facets: facet_bag(CategoryFacet::Income),
        };
        let exp = CashflowEvent::ExpenseObserved {
            id: "rent".into(),
            category: "housing".into(),
            payer: MemberId::new(),
            amount: Currency::<USD>::new(Decimal::new(200_000, 2)),
            at: d,
            facets: facet_bag(CategoryFacet::Essential),
        };
        log.append(encode(&inc, EventId::new(), t, t, actor()))
            .unwrap();
        log.append(encode(&exp, EventId::new(), t, t, actor()))
            .unwrap();
        let state = CashflowState::from_log(&log);
        let v = CashflowView::new(&state);
        let income = v.sum_by_mfn(
            MfnWindow::from_origin(YearMonth::new(2026, 1).unwrap(), 1),
            |f| f.facets.has(CategoryFacet::Income),
        );
        let essential = v.sum_by_mfn(
            MfnWindow::from_origin(YearMonth::new(2026, 1).unwrap(), 1),
            |f| f.facets.has(CategoryFacet::Essential),
        );
        assert_eq!(income, vec![5000.0]);
        assert_eq!(essential, vec![2000.0]);
    }

    // ---- FX conversion at the ledger boundary (bead 1th / ADR 0054) -------

    fn cad_facet_bag(cat: CategoryFacet) -> FacetBag {
        let mut b = facet_bag(cat);
        b.currency = crate::facet::CurrencyFacet::Cad;
        b
    }

    /// A single CAD-tagged essential expense, $1000 CAD/month at 2026-01.
    fn cad_essential_state(amount_cad: i64) -> CashflowState {
        let mut log = EventLog::in_memory();
        let d = Date::from_ymd(2026, 1, 1).unwrap();
        let t = Timestamp::from_date(d);
        let exp = CashflowEvent::ExpenseObserved {
            id: "groceries".into(),
            category: "groceries".into(),
            payer: MemberId::new(),
            amount: Currency::<USD>::new(Decimal::new(amount_cad, 0)),
            at: d,
            facets: cad_essential_state_facets(),
        };
        log.append(encode(&exp, EventId::new(), t, t, actor()))
            .unwrap();
        CashflowState::from_log(&log)
    }
    fn cad_essential_state_facets() -> FacetBag {
        cad_facet_bag(CategoryFacet::Essential)
    }

    #[test]
    fn cad_flow_converts_at_path_rate() {
        // $1000 CAD at USD/CAD level 1.25 → 1000 / 1.25 = $800 USD.
        let state = cad_essential_state(1000);
        let v = CashflowView::with_fx(
            &state,
            Decimal::new(125, 2),
            Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap()),
        );
        let out =
            v.essential_per_month(MfnWindow::from_origin(YearMonth::new(2026, 1).unwrap(), 1));
        assert!(
            (out[0] - 800.0).abs() < 1e-9,
            "CAD 1000 at level 1.25 should convert to USD 800; got {}",
            out[0]
        );
    }

    #[test]
    fn cad_flow_at_parity_level_is_face_value() {
        // Level 1.0 (parity) → CAD amount unchanged. Same as no-FX view.
        let state = cad_essential_state(1000);
        let v_fx = CashflowView::with_fx(
            &state,
            Decimal::ONE,
            Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap()),
        );
        let v_plain = CashflowView::new(&state);
        let w = MfnWindow::from_origin(YearMonth::new(2026, 1).unwrap(), 1);
        assert_eq!(v_fx.essential_per_month(w), vec![1000.0]);
        // Byte-identity: a parity FX view == a no-FX view for CAD flows too.
        assert_eq!(
            v_fx.essential_per_month(w),
            v_plain.essential_per_month(w),
            "parity level must equal the no-FX (face-value) sum"
        );
    }

    #[test]
    fn usd_flow_is_never_converted_even_with_fx_rate() {
        // A USD-tagged flow must pass through unchanged regardless of the
        // path FX rate — only CAD flows convert. This is the byte-identity
        // guarantee for the default-USD plan.
        let mut log = EventLog::in_memory();
        let d = Date::from_ymd(2026, 1, 1).unwrap();
        let t = Timestamp::from_date(d);
        let exp = CashflowEvent::ExpenseObserved {
            id: "us_premium".into(),
            category: "us_premium".into(),
            payer: MemberId::new(),
            amount: Currency::<USD>::new(Decimal::new(1000, 0)),
            at: d,
            facets: facet_bag(CategoryFacet::Essential), // USD
        };
        log.append(encode(&exp, EventId::new(), t, t, actor()))
            .unwrap();
        let state = CashflowState::from_log(&log);
        let v = CashflowView::with_fx(&state, Decimal::new(140, 2), t); // level 1.40
        let out =
            v.essential_per_month(MfnWindow::from_origin(YearMonth::new(2026, 1).unwrap(), 1));
        assert_eq!(out, vec![1000.0], "USD flow must not be FX-converted");
    }

    #[test]
    fn secular_cad_appreciation_raises_usd_cost_of_cad_liability() {
        // The genuine FX tail (research memo): CAD strengthens (USD/CAD level
        // FALLS toward parity) → a CAD liability costs MORE USD. Level 1.40
        // (weak CAD) vs 1.05 (strong CAD) on the same CAD 1000 liability.
        let state = cad_essential_state(1000);
        let t = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let weak_cad = CashflowView::with_fx(&state, Decimal::new(140, 2), t);
        let strong_cad = CashflowView::with_fx(&state, Decimal::new(105, 2), t);
        let w = MfnWindow::from_origin(YearMonth::new(2026, 1).unwrap(), 1);
        let usd_when_weak = weak_cad.essential_per_month(w)[0]; // 1000/1.40 ≈ 714
        let usd_when_strong = strong_cad.essential_per_month(w)[0]; // 1000/1.05 ≈ 952
        assert!(
            usd_when_strong > usd_when_weak,
            "a stronger CAD must raise the USD cost of a CAD liability: \
             strong={usd_when_strong} weak={usd_when_weak}"
        );
    }

    // ---- per-month FX conversion (merrillfront-a9dj) ----------------------

    /// CAD $1000 essential in BOTH 2026-01 and 2026-02.
    fn cad_essential_two_months() -> CashflowState {
        let mut log = EventLog::in_memory();
        for (y, m) in [(2026, 1), (2026, 2)] {
            let d = Date::from_ymd(y, m, 1).unwrap();
            let t = Timestamp::from_date(d);
            let exp = CashflowEvent::ExpenseObserved {
                id: "groceries".into(),
                category: "groceries".into(),
                payer: MemberId::new(),
                amount: Currency::<USD>::new(Decimal::new(1000, 0)),
                at: d,
                facets: cad_essential_state_facets(),
            };
            log.append(encode(&exp, EventId::new(), t, t, actor()))
                .unwrap();
        }
        CashflowState::from_log(&log)
    }

    #[test]
    fn with_fx_per_month_converts_each_month_at_its_own_rate() {
        // Jan at level 1.25 → 1000/1.25 = 800; Feb at level 1.00 → 1000.
        // A single (flat) view would value BOTH months at one rate — the a9dj
        // bug. The per-month view must value each at its OWN realized rate.
        let state = cad_essential_two_months();
        let t = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let mut levels = std::collections::BTreeMap::new();
        levels.insert(YearMonth::new(2026, 1).unwrap(), Decimal::new(125, 2));
        levels.insert(YearMonth::new(2026, 2).unwrap(), Decimal::ONE);
        let v = CashflowView::with_fx_per_month(&state, &levels, Decimal::ONE, t);
        let out =
            v.essential_per_month(MfnWindow::from_origin(YearMonth::new(2026, 1).unwrap(), 2));
        assert!(
            (out[0] - 800.0).abs() < 1e-9,
            "Jan @1.25 → 800; got {}",
            out[0]
        );
        assert!(
            (out[1] - 1000.0).abs() < 1e-9,
            "Feb @1.00 → 1000; got {}",
            out[1]
        );
    }

    #[test]
    fn with_fx_per_month_constant_equals_flat() {
        // Degenerate series (every month + fallback at the same level) must be
        // byte-identical to the flat `with_fx` — the golden-safety guarantee
        // for a constant-FX / USD path.
        let state = cad_essential_two_months();
        let t = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let level = Decimal::new(137, 2);
        let mut levels = std::collections::BTreeMap::new();
        levels.insert(YearMonth::new(2026, 1).unwrap(), level);
        levels.insert(YearMonth::new(2026, 2).unwrap(), level);
        let per_month = CashflowView::with_fx_per_month(&state, &levels, level, t);
        let flat = CashflowView::with_fx(&state, level, t);
        let w = MfnWindow::from_origin(YearMonth::new(2026, 1).unwrap(), 2);
        assert_eq!(
            per_month.essential_per_month(w),
            flat.essential_per_month(w),
            "constant per-month series must equal the flat view"
        );
    }

    // ---- price-level series (merrillfront-ia0j / ADR 0064) ----------------

    /// A USD income of $1000 in BOTH 2026-01 and 2026-02 — exercises
    /// `net_income_at_mfn` / `sum_by_mfn` over a known multi-month income.
    fn usd_income_two_months() -> CashflowState {
        let mut log = EventLog::in_memory();
        for (y, m) in [(2026, 1), (2026, 2)] {
            let d = Date::from_ymd(y, m, 1).unwrap();
            let t = Timestamp::from_date(d);
            let ev = CashflowEvent::IncomeObserved {
                id: "wages".into(),
                category: "wages".into(),
                member: MemberId::new(),
                amount: Currency::<USD>::new(Decimal::new(1000, 0)),
                at: d,
                facets: facet_bag(CategoryFacet::Income),
            };
            log.append(encode(&ev, EventId::new(), t, t, actor()))
                .unwrap();
        }
        CashflowState::from_log(&log)
    }

    #[test]
    fn price_level_degenerate_map_is_identity() {
        // A price-level map of all 1.0 (+ fallback 1.0) leaves nominal flows
        // unchanged: sum_by_mfn / net_income_at_mfn over a known income equal
        // the no-deflation (None) sums. The inflation-axis analogue of
        // `with_fx_per_month_constant_equals_flat` — the golden-safety
        // guarantee for a no-inflation path. (Task 4 stores the series but does
        // not yet consume it, so this holds for ANY map until Task 5; the
        // all-1.0 map is the invariant that must hold FOREVER.)
        let state = usd_income_two_months();
        let mut levels = std::collections::BTreeMap::new();
        levels.insert(YearMonth::new(2026, 1).unwrap(), Decimal::ONE);
        levels.insert(YearMonth::new(2026, 2).unwrap(), Decimal::ONE);
        let degenerate =
            CashflowView::with_price_level_per_month(&state, Cow::Borrowed(&levels), Decimal::ONE);
        let plain = CashflowView::new(&state);
        let w = MfnWindow::from_origin(YearMonth::new(2026, 1).unwrap(), 2);
        assert_eq!(
            degenerate.net_income_at_mfn(w),
            plain.net_income_at_mfn(w),
            "all-1.0 price-level map must equal the no-deflation net income"
        );
        assert_eq!(
            degenerate.sum_by_mfn(w, |_| true),
            plain.sum_by_mfn(w, |_| true),
            "all-1.0 price-level map must equal the no-deflation sum"
        );
        // Both views see the $1000 income in each of the two months.
        assert_eq!(degenerate.net_income_at_mfn(w), vec![1000.0, 1000.0]);
    }

    /// A `PathDependenceFacet::Nominal` income flow of `amount` at 2026-02 (the
    /// month the deflation test puts at price level 1.25), to exercise read-time
    /// deflation of the nominal annuity stream.
    fn nominal_income_state(amount: i64) -> CashflowState {
        let mut log = EventLog::in_memory();
        let d = Date::from_ymd(2026, 2, 1).unwrap();
        let t = Timestamp::from_date(d);
        let mut facets = facet_bag(CategoryFacet::Income);
        facets.path_dependence = PathDependenceFacet::Nominal;
        let ev = CashflowEvent::IncomeObserved {
            id: "annuity_payout_nominal".into(),
            category: "annuity_payout_nominal".into(),
            member: MemberId::new(),
            amount: Currency::<USD>::new(Decimal::new(amount, 0)),
            at: d,
            facets,
        };
        log.append(encode(&ev, EventId::new(), t, t, actor()))
            .unwrap();
        CashflowState::from_log(&log)
    }

    /// An `Independent` (real) essential expense of `amount` at 2026-02 — must
    /// pass through the price-level series unchanged.
    fn real_essential_state(amount: i64) -> CashflowState {
        let mut log = EventLog::in_memory();
        let d = Date::from_ymd(2026, 2, 1).unwrap();
        let t = Timestamp::from_date(d);
        let exp = CashflowEvent::ExpenseObserved {
            id: "rent".into(),
            category: "housing".into(),
            payer: MemberId::new(),
            amount: Currency::<USD>::new(Decimal::new(amount, 0)),
            at: d,
            facets: facet_bag(CategoryFacet::Essential), // Independent default
        };
        log.append(encode(&exp, EventId::new(), t, t, actor()))
            .unwrap();
        CashflowState::from_log(&log)
    }

    #[test]
    fn nominal_flow_deflated_real_flow_unchanged() {
        // Price level at the target month (2026-02) = 1.25 (fallback 1.0). A
        // `Nominal`-tagged income of 1000 reads as 1000 / 1.25 = 800 real; an
        // `Independent`/Essential flow of 1000 passes through unchanged at 1000.
        // The inflation-axis analogue of `with_fx_per_month_converts_each_month_*`.
        let target = YearMonth::new(2026, 2).unwrap();
        let mut levels = std::collections::BTreeMap::new();
        levels.insert(target, Decimal::new(125, 2)); // 1.25
        let w = MfnWindow::from_origin(YearMonth::new(2026, 2).unwrap(), 1);

        // Nominal flow → deflated by P(month).
        let nominal_state = nominal_income_state(1000);
        let v_nominal = CashflowView::with_price_level_per_month(
            &nominal_state,
            Cow::Borrowed(&levels),
            Decimal::ONE,
        );
        let nominal_out = v_nominal.net_income_at_mfn(w);
        assert!(
            (nominal_out[0] - 800.0).abs() < 1e-9,
            "Nominal flow 1000 at P=1.25 must deflate to 800 real; got {}",
            nominal_out[0]
        );

        // Real (Independent) flow → unchanged at face value.
        let real_state = real_essential_state(1000);
        let v_real = CashflowView::with_price_level_per_month(
            &real_state,
            Cow::Borrowed(&levels),
            Decimal::ONE,
        );
        let real_out = v_real.essential_per_month(w);
        assert!(
            (real_out[0] - 1000.0).abs() < 1e-9,
            "Independent (real) flow 1000 must pass through unchanged at 1000; got {}",
            real_out[0]
        );
    }

    // ---- batched triple read (kernel/oracle hot path, bead crdp) -----------

    /// The batched one-pass read must be BITWISE equal to the three separate
    /// accessors on a state mixing USD/CAD currencies, Independent/Nominal
    /// path-dependence and all three predicate families — under a view
    /// carrying both a per-month FX series and a price-level series (the
    /// strategy/fold view shape).
    #[test]
    fn batched_triple_equals_separate_reads_bitwise() {
        let mut log = EventLog::in_memory();
        let member = MemberId::new();
        for (y, m) in [(2026, 1), (2026, 2), (2026, 3)] {
            let d = Date::from_ymd(y, m, 1).unwrap();
            let t = Timestamp::from_date(d);
            // USD income (Independent), CAD essential, USD discretionary,
            // NOMINAL income (annuity-shaped) — every conversion arm.
            let mut nominal_income_facets = facet_bag(CategoryFacet::Income);
            nominal_income_facets.path_dependence = PathDependenceFacet::Nominal;
            let events = vec![
                CashflowEvent::IncomeObserved {
                    id: "wages".into(),
                    category: "wages".into(),
                    member,
                    amount: Currency::<USD>::new(Decimal::new(123_456, 2)),
                    at: d,
                    facets: facet_bag(CategoryFacet::Income),
                },
                CashflowEvent::ExpenseObserved {
                    id: "groceries".into(),
                    category: "groceries".into(),
                    payer: member,
                    amount: Currency::<USD>::new(Decimal::new(98_765, 2)),
                    at: d,
                    facets: cad_facet_bag(CategoryFacet::Essential),
                },
                CashflowEvent::ExpenseObserved {
                    id: "travel".into(),
                    category: "travel".into(),
                    payer: member,
                    amount: Currency::<USD>::new(Decimal::new(45_600, 2)),
                    at: d,
                    facets: facet_bag(CategoryFacet::Discretionary),
                },
                CashflowEvent::IncomeObserved {
                    id: "annuity".into(),
                    category: "annuity_payout_nominal".into(),
                    member,
                    amount: Currency::<USD>::new(Decimal::new(70_000, 2)),
                    at: d,
                    facets: nominal_income_facets,
                },
            ];
            for ev in events {
                log.append(encode(&ev, EventId::new(), t, t, actor()))
                    .unwrap();
            }
        }
        let state = CashflowState::from_log(&log);

        let t0 = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let mut fx_levels = std::collections::BTreeMap::new();
        fx_levels.insert(YearMonth::new(2026, 1).unwrap(), Decimal::new(125, 2));
        fx_levels.insert(YearMonth::new(2026, 2).unwrap(), Decimal::new(137, 2));
        let mut price_levels = std::collections::BTreeMap::new();
        price_levels.insert(YearMonth::new(2026, 2).unwrap(), Decimal::new(102, 2));
        price_levels.insert(YearMonth::new(2026, 3).unwrap(), Decimal::new(104, 2));
        let v = CashflowView::with_fx_and_price_level_per_month(
            &state,
            &fx_levels,
            Decimal::new(140, 2),
            t0,
            Cow::Borrowed(&price_levels),
            Decimal::ONE,
        );

        let w = MfnWindow::from_origin(YearMonth::new(2026, 1).unwrap(), 4);
        let income = v.net_income_at_mfn(w);
        let essential = v.essential_per_month(w);
        let flex = v.flex_per_month(w);

        let (mut bi, mut be, mut bf) = (vec![0.0; 4], vec![0.0; 4], vec![0.0; 4]);
        v.income_essential_flex_by_mfn(w, &mut bi, &mut be, &mut bf);

        let bits = |xs: &[f64]| xs.iter().map(|x| x.to_bits()).collect::<Vec<_>>();
        assert_eq!(bits(&income), bits(&bi), "income mismatch");
        assert_eq!(bits(&essential), bits(&be), "essential mismatch");
        assert_eq!(bits(&flex), bits(&bf), "flex mismatch");
        // Non-vacuity: every family saw a non-zero month.
        assert!(income.iter().any(|x| *x != 0.0));
        assert!(essential.iter().any(|x| *x != 0.0));
        assert!(flex.iter().any(|x| *x != 0.0));
    }

    /// mjyq cache-invalidation lock: a path-emitted envelope folded into the
    /// LIVE state (the runner's pattern) must leave the batched read both
    /// (a) reflecting the new flow and (b) still bitwise-equal to the three
    /// separate accessors — proving the per-flow read cache is rebuilt with
    /// the schedule, for cached (USD) and uncached (CAD) flows alike.
    #[test]
    fn batched_triple_stays_bitwise_after_fold() {
        let mut state = cad_essential_two_months();
        let d = Date::from_ymd(2026, 2, 1).unwrap();
        let t = Timestamp::from_date(d);
        // Fold one USD income (cache-eligible) and one CAD essential
        // (per-read conversion) into the live state.
        let inc = CashflowEvent::IncomeObserved {
            id: "late_wages".into(),
            category: "wages".into(),
            member: MemberId::new(),
            amount: Currency::<USD>::new(Decimal::new(123_456, 2)),
            at: d,
            facets: facet_bag(CategoryFacet::Income),
        };
        let exp = CashflowEvent::ExpenseObserved {
            id: "late_groceries".into(),
            category: "groceries".into(),
            payer: MemberId::new(),
            amount: Currency::<USD>::new(Decimal::new(98_765, 2)),
            at: d,
            facets: cad_facet_bag(CategoryFacet::Essential),
        };
        state.fold(&encode(&inc, EventId::new(), t, t, actor()));
        state.fold(&encode(&exp, EventId::new(), t, t, actor()));

        let mut fx_levels = std::collections::BTreeMap::new();
        fx_levels.insert(YearMonth::new(2026, 1).unwrap(), Decimal::new(125, 2));
        fx_levels.insert(YearMonth::new(2026, 2).unwrap(), Decimal::new(137, 2));
        let v = CashflowView::with_fx_per_month(&state, &fx_levels, Decimal::new(140, 2), t);

        let w = MfnWindow::from_origin(YearMonth::new(2026, 1).unwrap(), 3);
        let income = v.net_income_at_mfn(w);
        let essential = v.essential_per_month(w);
        let flex = v.flex_per_month(w);
        let (mut bi, mut be, mut bf) = (vec![0.0; 3], vec![0.0; 3], vec![0.0; 3]);
        v.income_essential_flex_by_mfn(w, &mut bi, &mut be, &mut bf);

        let bits = |xs: &[f64]| xs.iter().map(|x| x.to_bits()).collect::<Vec<_>>();
        assert_eq!(bits(&income), bits(&bi), "income mismatch after fold");
        assert_eq!(bits(&essential), bits(&be), "essential mismatch after fold");
        assert_eq!(bits(&flex), bits(&bf), "flex mismatch after fold");
        // Non-vacuity: the folded flows are visible in the batched read.
        assert!(bi[1] != 0.0, "folded USD income must appear in 2026-02");
        assert!(
            be[1] > be[0],
            "folded CAD essential must add to 2026-02 over the base month"
        );
    }

    #[test]
    fn with_fx_per_month_uncovered_month_uses_fallback() {
        // Feb absent from the map → falls back to the fallback level (1.25),
        // exactly as the flat view would treat it.
        let state = cad_essential_two_months();
        let t = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let mut levels = std::collections::BTreeMap::new();
        levels.insert(YearMonth::new(2026, 1).unwrap(), Decimal::ONE); // Jan covered @1.0
        let v = CashflowView::with_fx_per_month(&state, &levels, Decimal::new(125, 2), t);
        let out =
            v.essential_per_month(MfnWindow::from_origin(YearMonth::new(2026, 1).unwrap(), 2));
        assert!(
            (out[0] - 1000.0).abs() < 1e-9,
            "Jan @1.0 → 1000; got {}",
            out[0]
        );
        assert!(
            (out[1] - 800.0).abs() < 1e-9,
            "Feb uncovered → fallback 1.25 → 800; got {}",
            out[1]
        );
    }

    /// A single $10,000 salary (earned) inflow in 2030. Build a state, then read
    /// income with and without a withholding table.
    fn salary_state() -> CashflowState {
        let mut log = EventLog::in_memory();
        let d = Date::from_ymd(2030, 3, 1).unwrap();
        let t = Timestamp::from_date(d);
        let ev = CashflowEvent::IncomeObserved {
            id: "salary".into(),
            category: "wages".into(),
            member: MemberId::new(),
            amount: Currency::<USD>::new(Decimal::new(10_000, 0)),
            at: d,
            facets: facet_bag(CategoryFacet::Income), // TaxFacet::EmploymentSalary ⇒ earned
        };
        log.append(encode(&ev, EventId::new(), t, t, actor()))
            .unwrap();
        CashflowState::from_log(&log)
    }

    /// ADR 0079: with a withholding table the income accessors return earned
    /// income NET of `earned × rate`; without one they return gross. The batched
    /// accessor and `net_income_at_mfn` agree (the bitwise contract holds under
    /// withholding).
    #[test]
    fn withholding_nets_earned_income() {
        let state = salary_state();
        let window = MfnWindow::from_origin(YearMonth::new(2030, 1).unwrap(), 12);
        // March is offset 2 (Jan, Feb, Mar).
        let mar = 2usize;

        // No table → gross $10,000.
        let bare = CashflowView::new(&state);
        assert!((bare.net_income_at_mfn(window)[mar] - 10_000.0).abs() < 1e-9);

        // With a 25% rate → take-home $7,500.
        let rates = std::collections::BTreeMap::from([(2030i32, 0.25f64)]);
        let v = CashflowView::new(&state).with_withholding_rates(&rates);
        let net = v.net_income_at_mfn(window);
        assert!(
            (net[mar] - 7_500.0).abs() < 1e-9,
            "expected 10000 − 25% = 7500; got {}",
            net[mar]
        );

        // Batched accessor agrees with net_income_at_mfn (bitwise contract).
        let (mut inc, mut ess, mut flx) = ([0.0; 12], [0.0; 12], [0.0; 12]);
        v.income_essential_flex_by_mfn(window, &mut inc, &mut ess, &mut flx);
        assert_eq!(inc[mar].to_bits(), net[mar].to_bits());
    }

    /// A year absent from the table reads as rate 0 — no withholding, gross.
    #[test]
    fn withholding_absent_year_passes_gross() {
        let state = salary_state();
        let window = MfnWindow::from_origin(YearMonth::new(2030, 1).unwrap(), 12);
        let rates = std::collections::BTreeMap::from([(2099i32, 0.25f64)]); // wrong year
        let v = CashflowView::new(&state).with_withholding_rates(&rates);
        assert!((v.net_income_at_mfn(window)[2] - 10_000.0).abs() < 1e-9);
    }

    // ---- ADR 0098 inc5a: tax-only foreign-dividend legs vs spendable income --

    /// Build a single 2026-01 `IncomeObserved` with an explicit `TaxFacet`,
    /// tagged `CategoryFacet::Income` (the shape the foreign-dividend layer and
    /// the realized-gain path both emit).
    fn income_leg_state(amount: i64, tax: TaxFacet) -> CashflowState {
        let mut log = EventLog::in_memory();
        let d = Date::from_ymd(2026, 1, 1).unwrap();
        let t = Timestamp::from_date(d);
        let mut facets = facet_bag(CategoryFacet::Income);
        facets.tax = tax;
        let ev = CashflowEvent::IncomeObserved {
            id: "leg".into(),
            category: "leg".into(),
            member: MemberId::new(),
            amount: Currency::<USD>::new(Decimal::new(amount, 0)),
            at: d,
            facets,
        };
        log.append(encode(&ev, EventId::new(), t, t, actor()))
            .unwrap();
        CashflowState::from_log(&log)
    }

    /// The `ForeignWithholdingPaid` administrative carry leg (ADR 0098 inc4)
    /// rides on a `CategoryFacet::Income` event but is NOT spendable income — it
    /// must be EXCLUDED from every spendable-/forward-income accessor
    /// (`net_income_at_mfn`, the batched `income_essential_flex_by_mfn`, and the
    /// raw `sum_by_mfn(is_income_not_savings)`), so a non-tax aggregator can never
    /// double-count it against the GROSS dividend legs that already include it.
    #[test]
    fn foreign_withholding_carry_excluded_from_spendable_income() {
        let state = income_leg_state(1_500, TaxFacet::ForeignWithholdingPaid);
        let v = CashflowView::new(&state);
        let w = MfnWindow::from_origin(YearMonth::new(2026, 1).unwrap(), 1);

        assert_eq!(
            v.net_income_at_mfn(w),
            vec![0.0],
            "ForeignWithholdingPaid must not count as spendable income"
        );
        assert_eq!(
            v.sum_by_mfn(w, |f| f.is_income_not_savings()),
            vec![0.0],
            "ForeignWithholdingPaid must not match the shared income predicate"
        );
        let (mut inc, mut ess, mut flx) = ([0.0; 1], [0.0; 1], [0.0; 1]);
        v.income_essential_flex_by_mfn(w, &mut inc, &mut ess, &mut flx);
        // The batched read seeds each accumulator at the IEEE additive identity
        // `-0.0`, so an excluded leg leaves a (signed) zero — value-equal to 0.0.
        assert_eq!(
            inc[0], 0.0,
            "batched income read must also exclude the withholding carry"
        );
    }

    /// Declared dividends are new income; portfolio tax receipts explicitly
    /// carry TaxObservation instead, even when the tax character is identical.
    #[test]
    fn gross_dividend_and_salary_legs_still_count_as_income() {
        for tax in [
            TaxFacet::QualifiedDividendUS,
            TaxFacet::ForeignDividendWithheld,
            TaxFacet::EmploymentSalary,
        ] {
            let state = income_leg_state(2_000, tax);
            let v = CashflowView::new(&state);
            let w = MfnWindow::from_origin(YearMonth::new(2026, 1).unwrap(), 1);
            assert_eq!(
                v.net_income_at_mfn(w),
                vec![2_000.0],
                "a {tax:?} income leg must still count as spendable income at the view layer"
            );
        }
    }
    #[test]
    fn replayed_tax_observations_are_not_spendable_income() {
        for tax in [
            TaxFacet::DeemedDispositionGain,
            TaxFacet::QualifiedDividendUS,
            TaxFacet::Plan457bDistribution,
            TaxFacet::EmploymentSalary,
        ] {
            for dollars in [-87_000, 2_000] {
                let d = Date::from_ymd(2026, 1, 1).unwrap();
                let t = Timestamp::from_date(d);
                let mut log = EventLog::in_memory();
                let ev = CashflowEvent::IncomeObserved {
                    id: "tax-only".into(),
                    category: "tax-only".into(),
                    member: MemberId::new(),
                    amount: Currency::<USD>::new(Decimal::new(dollars, 0)),
                    at: d,
                    facets: FacetBag {
                        category: CategoryFacet::TaxObservation,
                        tax,
                        ..facet_bag(CategoryFacet::TaxObservation)
                    },
                };
                log.append(encode(&ev, EventId::new(), t, t, actor()))
                    .unwrap();
                let state = CashflowState::from_log(&log);
                let view = CashflowView::new(&state);
                let w = MfnWindow::from_origin(YearMonth::new(2026, 1).unwrap(), 1);
                assert_eq!(view.net_income_at_mfn(w), vec![0.0]);
                let (mut inc, mut ess, mut flex) = ([0.; 1], [0.; 1], [0.; 1]);
                view.income_essential_flex_by_mfn(w, &mut inc, &mut ess, &mut flex);
                assert_eq!((inc, ess, flex), ([0.], [0.], [0.]));
            }
        }
    }
    #[test]
    #[should_panic(expected = "missing occurrence valuation for cashflow")]
    fn explicit_currency_prices_cannot_silently_fall_back_to_parity() {
        let mut log = EventLog::in_memory();
        let d = Date::from_ymd(2026, 1, 1).unwrap();
        let t = Timestamp::from_date(d);
        let event = CashflowEvent::IncomeObserved {
            id: "cad_salary".into(),
            category: "income".into(),
            member: MemberId::new(),
            amount: Currency::new(Decimal::from(100)),
            at: d,
            facets: FacetBag {
                currency: crate::CurrencyFacet::Cad,
                ..facet_bag(CategoryFacet::Income)
            },
        };
        log.append(encode(&event, EventId::new(), t, t, actor()))
            .unwrap();
        let state = CashflowState::from_log(&log);
        let prices = std::collections::BTreeMap::new();
        CashflowView::new(&state)
            .with_valuations(Cow::Borrowed(&prices))
            .sum_by_mfn(
                MfnWindow::from_origin(YearMonth::new(2026, 1).unwrap(), 1),
                |f| f.is_income_not_savings(),
            );
    }
}
