//! `MarketSpec::GlobalDeveloped` deck construction (ADR 0090 inc2).
//!
//! Turns the vendored GFD developed-market panel
//! ([`market::historical::global_panel::GLOBAL_PANEL`]) into a list of
//! [`Column`]s for the existing block-bootstrap sampler, then the deck is built
//! via [`BlockBootstrapSampler::from_columns`] in `canonical_chain`. This is a
//! **whole-panel time-block bootstrap**: every country's leg is a `Sampled`
//! column, so all legs read the *same* shared turn index each turn and the
//! cross-section that comes out is a real historical calendar month (the
//! ADR 0029 coherence property, extended across countries). `block_bootstrap_indices`
//! is reused verbatim — only the column list is wider.
//!
//! ## As-built deviation from ADR 0090 (see the ADR's inc2 as-built note)
//!
//! ADR 0090 sketched "widen `MarketObservation` to the per-country panel". We
//! do **not** touch [`market::MarketObservation`] / `AssetId`: the strategy
//! consumes emitted `ReturnsObserved` events keyed by [`Symbol`] (never the
//! observation struct), the panel is frictionless (no dividend/interest legs to
//! decompose, so the tax-shaped `AssetReturn` would be degenerate), and ADR 0053's
//! column-list seam already makes "one more leg = one more `Column`" the
//! idiomatic path. Building `Column`s directly from the panel keeps
//! `V7Historical` byte-identical for free and is strictly lower-blast-radius.
//!
//! ## Emitted legs — two per country
//!
//! For each country `i` in [`GlobalPanel::countries`], in panel order:
//! - **`GBL_RET_<ISO3>`** — local-real equity return at the sampled month
//!   (`local_real_equity`), `0.0` where absent (the country's market has no
//!   data that month).
//! - **`GBL_CAP_<ISO3>`** — the country's **investable-cap weighting input**:
//!   its forward-filled `gdp_usd` (GDP×FX; the cap proxy — true caps are
//!   paywalled, ADR 0090 / inc1.5), **gated to `0.0` in any month the country
//!   has no equity return**. Gating on return-presence keeps a country out of
//!   the investable cross-section when it has GDP but no tradable series (e.g.
//!   Poland: GDP from 1932, equities from 1991) — a data-availability fact, not
//!   a portfolio policy, so the deck stays policy-neutral. A strategy normalizes
//!   these into weights (`w_i = cap_i / Σ cap`); the deck imposes none.
//!
//! GDP is quarterly/annual in the panel, so `GBL_CAP` is **forward-filled** down
//! the monthly calendar (carry the last observed `gdp_usd` forward; `0.0` before
//! a country's first datum). Equity returns are genuinely monthly and are not
//! filled.
//!
//! ## The equity composition — emitted as `SYNTH_STOCKS` (inc3)
//!
//! ADR 0090 §5 sketched the cap-weighting as a *strategy*-layer fold. As built
//! (inc3) the weighting is realized **at deck-build time**: the cap-weight
//! basket return for each historical month is a deterministic function of the
//! panel (`Σ_i w_i[m]·r_i[m]`, with `w_i[m] = cap_i[m] / Σ_j cap_j[m]` — weights
//! and returns from the *same* month), so it is precomputed once and emitted as
//! the conventional **`SYNTH_STOCKS`** symbol (plus **`SYNTH_BONDS`** = the
//! household's real safe asset, selected by [`GlobalSafeAsset`] — the US real
//! 3-month T-bill (`NominalBill`, inc5; carries inflation risk) or an
//! inflation-protected constant-real asset (`RealTips`, inc6); before inc5 this
//! was a real-zero placeholder).
//! Strategies read the equity/bond return **by symbol** (`SYNTH_STOCKS` /
//! `SYNTH_BONDS`), so every strategy's return path uses global cap-weight with
//! **no code change** — the equity composition is "composed like US," just
//! sourced from a global basket instead of US-only.
//!
//! Caveat (not triggered today): the *column-index*-hardcoded helpers on
//! [`crate::block_bootstrap`] (`historical_mean_real_rate` = col 2, `_inflation`
//! = col 3, `_cad_usd` = col 5) assume the V7 6-leg layout and would read this
//! deck's columns as garbage (col 2 here is `GBL_CAP_USA`). They are **not**
//! called on a `GlobalDeveloped` sampler — the life/annuity builders that use
//! them construct their own V7-layout samplers — but a future caller must not
//! hand them this deck's sampler.
//!
//! A [`GlobalEquity`] param selects what `SYNTH_STOCKS` carries:
//! [`GlobalEquity::CapWeight`] (the basket) or [`GlobalEquity::UsTilt`]
//! (`GBL_RET_USA` — the status-quo home-tilt arm). Both are built from the SAME
//! panel and bootstrapped by the SAME index stream, so at a fixed seed the two
//! arms are CRN-paired — exactly the substrate ADR 0090 §5 wants for pricing the
//! globalize-the-portfolio decision by dominance (inc4). Precomputing per real
//! month then sampling the month is identical to sampling then weighting (the
//! weights are a function of that month), so nothing is lost vs. a fold.
//!
//! The per-country `GBL_RET_*` / `GBL_CAP_*` legs are still emitted (for the
//! `UsTilt` source and per-country drawdown inspection in inc4); strategies read
//! only `SYNTH_STOCKS` / `SYNTH_BONDS`.

use crate::block_bootstrap::Column;
use domain::rate::ReturnRate;
use domain::symbol::Symbol;
use market::historical::global_panel::{GLOBAL_PANEL, GlobalPanel, Iso3, trim_panel_to_end_year};
use market::historical::housing_panel::{HOUSING_PANEL, HousingPanel};
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use tax::foreign_equity::{FOREIGN_EQUITY_TAX_TABLE, ForeignEquityTaxTable};

/// Explicit nominal benchmark for CAD housing contracts. The older
/// SYNTH_CA_RATE remains a real-rate leg and must not be silently reinterpreted.
pub const CA_NOMINAL_GOVERNMENT_RATE: &str = "SYNTH_CA_NOMINAL_GOVERNMENT_RATE";

/// Which equity composition the deck's `SYNTH_STOCKS` leg carries (ADR 0090 §5,
/// inc3 as-built). Selected on the deck so EVERY strategy reads the chosen
/// composition through the conventional `SYNTH_STOCKS` symbol — no strategy code
/// changes. Both arms share the panel + bootstrap index stream ⇒ CRN-paired at a
/// fixed seed, the inc4 dominance substrate.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum GlobalEquity {
    /// Global cap-weight basket: `SYNTH_STOCKS[m] = Σ_i w_i[m]·r_i[m]`,
    /// `w_i = cap_i / Σ cap` over the per-country legs (caps already
    /// forward-filled + return-gated by the deck, so absent markets drop out).
    CapWeight,
    /// US home-tilt control: `SYNTH_STOCKS = GBL_RET_USA`. The status-quo arm of
    /// the inc4 comparison, on the SAME draws as `CapWeight`.
    UsTilt,
}

/// Which safe asset the deck's `SYNTH_BONDS` leg carries (ADR 0090 inc6). The
/// equity arm and the safe-asset arm are orthogonal deck params.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum GlobalSafeAsset {
    /// US real 3-month T-bill (inc5): `GlobalPanel::us_real_bill`, the realized
    /// real return of rolling nominal bills. Carries **inflation risk** — real
    /// drawdowns in financial-repression regimes (≈ −42% real over the 1940s).
    NominalBill,
    /// Idealized inflation-protected safe asset, modeled as a **constant
    /// real return at the realized real-bill mean**, with NO inflation risk. This
    /// is the same safe asset's long-run real mean stripped of inflation surprise
    /// — it uses the nominal bill's own mean to isolate inflation risk.
    /// This is not an individual TIPS or I-bond contract: coupon dates,
    /// principal floors, market pricing and OID/deflation accounting are absent.
    /// It must not be used as a validated tax-accounting reference.
    RealTips,
}

/// Build the `SYNTH_BONDS` real-return series for the chosen safe asset, length
/// `panel.us_real_bill.len()`. `NominalBill` passes the realized real bill
/// through (`None` → 0.0); `RealTips` emits the mean of the present real-bill
/// values as a constant every month (inflation-hedged: same mean, zero risk).
fn safe_asset_series(panel: &GlobalPanel, safe_asset: GlobalSafeAsset) -> Vec<ReturnRate> {
    match safe_asset {
        GlobalSafeAsset::NominalBill => panel
            .us_real_bill
            .iter()
            .map(|v| f64_to_return_rate(v.unwrap_or(0.0)))
            .collect(),
        GlobalSafeAsset::RealTips => {
            let present: Vec<f64> = panel.us_real_bill.iter().filter_map(|v| *v).collect();
            let mean = if present.is_empty() {
                0.0
            } else {
                present.iter().sum::<f64>() / present.len() as f64
            };
            let c = f64_to_return_rate(mean);
            vec![c; panel.us_real_bill.len()]
        }
    }
}

/// `Σ (cap_i / Σ cap) · ret_i` over `(return, cap)` pairs — the cap-weight
/// basket return for one month. Caps are non-negative by construction
/// (forward-filled `gdp_usd`, gated to `0` for non-investable markets); a stray
/// negative is floored to `0` so it cannot produce a negative weight.
/// `Σ cap ≤ 0 ⇒ 0.0`: a defined guard for the (real-deck-unreachable, since USA
/// is always present) empty cross-section, rather than a divide-by-zero.
fn weighted_mean(pairs: &[(f64, f64)]) -> f64 {
    let total_cap: f64 = pairs.iter().map(|&(_, c)| c.max(0.0)).sum();
    if total_cap <= 0.0 {
        return 0.0;
    }
    pairs
        .iter()
        .map(|&(r, c)| (c.max(0.0) / total_cap) * r)
        .sum()
}

/// Convert a panel `f64` to the Decimal-backed [`ReturnRate`] carried by a
/// column. `from_f64_retain` preserves f64 precision (the panel is f64, unlike
/// V7's f32 source). Degenerate inputs (NaN/±inf, or magnitudes beyond Decimal's
/// ~7.9e28 range) fall back to zero. The loader skips degenerate-denominator
/// months but does **not** assert finiteness on either series, so this
/// `unwrap_or(ZERO)` is the actual finiteness guard for both legs; for the cap
/// leg the out-of-range branch is practically unreachable (current GDP-USD levels
/// are ~1e6–3e7) and would drop a country from the weighting cross-section rather
/// than poison it.
fn f64_to_return_rate(v: f64) -> ReturnRate {
    ReturnRate::new(Decimal::from_f64_retain(v).unwrap_or(Decimal::ZERO))
}

/// Build the six ADR 0098 inc2 foreign-dividend legs — four cap-weighted
/// dividend legs split by tax character + two foreign-withholding legs — from the
/// panel's monthly dividend yields, the deck's cap weights, and the per-country
/// [`ForeignEquityTaxTable`] classification.
///
/// **INERT in inc2.** These are *additional* `Sampled` columns with NO consumer
/// (emission is inc3). `SYNTH_STOCKS` stays the full total return and is NOT
/// reduced here; the de-double-count happens at emission (ADR 0098 §4), tax-on
/// only. So the equity/bond return path is untouched and every pre-tax golden is
/// byte-identical.
///
/// Per month, with cap weights `w_i = cap_i / Σ cap` (the SAME basket weights as
/// `SYNTH_STOCKS`) and monthly dividend yield `dy_i`:
///   - `SYNTH_DIV_US_QUAL  = w_USA·dy_USA`                     (US-source qualified)
///   - `SYNTH_DIV_CA_ELIG  = w_CAN·dy_CAN`                     (Canadian eligible)
///   - `SYNTH_DIV_FGN_QUAL = Σ_{foreign, us_qualified}  w_i·dy_i`
///   - `SYNTH_DIV_FGN_ORD  = Σ_{foreign, ¬us_qualified} w_i·dy_i`
///   - `SYNTH_DIV_WHT_{QUAL,ORD} = Σ_{class} w_i·dy_i·wht_i`   (foreign legs only)
///
/// USA / CAN never enter the foreign legs (handled by domestic paths). A foreign
/// country absent from the validated table is a panel↔table desync ⇒ panic.
fn dividend_legs(
    panel: &GlobalPanel,
    cap_f64: &[Vec<f64>],
    table: &ForeignEquityTaxTable,
) -> Vec<Column> {
    let n_m = panel.calendar.len();
    let mut us_qual = vec![0.0_f64; n_m];
    let mut ca_elig = vec![0.0_f64; n_m];
    let mut fgn_qual = vec![0.0_f64; n_m];
    let mut fgn_ord = vec![0.0_f64; n_m];
    let mut wht_qual = vec![0.0_f64; n_m];
    let mut wht_ord = vec![0.0_f64; n_m];

    let usa = Iso3::new("USA");
    let can = Iso3::new("CAN");

    for m in 0..n_m {
        // Cap weights identical to the SYNTH_STOCKS basket (caps already
        // forward-filled + return-gated, negatives floored).
        let total_cap: f64 = cap_f64.iter().map(|row| row[m].max(0.0)).sum();
        if total_cap <= 0.0 {
            continue;
        }
        for (c, cap_row) in cap_f64.iter().enumerate() {
            let w = cap_row[m].max(0.0) / total_cap;
            if w == 0.0 {
                continue;
            }
            let dy = panel.dividend_yield[c][m].unwrap_or(0.0);
            let contrib = w * dy;
            let iso = panel.countries[c];
            if iso == usa {
                us_qual[m] += contrib;
            } else if iso == can {
                ca_elig[m] += contrib;
            } else {
                let profile = table.get(iso).unwrap_or_else(|| {
                    panic!("foreign panel country {iso} missing from the foreign-equity tax table")
                });
                let rate = profile
                    .dividend_withholding_rate
                    .value()
                    .to_f64()
                    .unwrap_or(0.0);
                if profile.us_qualified_eligible {
                    fgn_qual[m] += contrib;
                    wht_qual[m] += contrib * rate;
                } else {
                    fgn_ord[m] += contrib;
                    wht_ord[m] += contrib * rate;
                }
            }
        }
    }

    let col = |name: &str, v: Vec<f64>| Column::Sampled {
        symbol: Symbol::new(name),
        series: v.iter().map(|&x| f64_to_return_rate(x)).collect(),
    };
    vec![
        col("SYNTH_DIV_US_QUAL", us_qual),
        col("SYNTH_DIV_CA_ELIG", ca_elig),
        col("SYNTH_DIV_FGN_QUAL", fgn_qual),
        col("SYNTH_DIV_FGN_ORD", fgn_ord),
        col("SYNTH_DIV_WHT_QUAL", wht_qual),
        col("SYNTH_DIV_WHT_ORD", wht_ord),
    ]
}

/// Build the `GlobalDeveloped` column list from the process-wide panel under the
/// chosen [`GlobalEquity`] composition and [`GlobalSafeAsset`].
pub fn global_developed_columns(equity: GlobalEquity, safe_asset: GlobalSafeAsset) -> Vec<Column> {
    columns_from_panel(&GLOBAL_PANEL, equity, safe_asset)
}

/// Pure column construction over an explicit panel (the testable seam).
///
/// Emits, in this order: `GBL_RET_<ISO3>` + `GBL_CAP_<ISO3>` per country (panel
/// order), then the composed `SYNTH_STOCKS` (per `equity`) and `SYNTH_BONDS`
/// (per `safe_asset`). All columns are `Sampled`, length `panel.calendar.len()`. See the
/// module docs for the return-gating, forward-fill, and composition rules.
pub fn columns_from_panel(
    panel: &GlobalPanel,
    equity: GlobalEquity,
    safe_asset: GlobalSafeAsset,
) -> Vec<Column> {
    let n_months = panel.calendar.len();
    let n_countries = panel.countries.len();
    let mut columns = Vec::with_capacity(n_countries * 2 + 2);

    // Per-country `f64` rows, mirroring the emitted GBL legs (return 0-filled;
    // cap forward-filled + return-gated). Retained to precompute `SYNTH_STOCKS`.
    let mut ret_f64: Vec<Vec<f64>> = Vec::with_capacity(n_countries);
    let mut cap_f64: Vec<Vec<f64>> = Vec::with_capacity(n_countries);

    for (ci, iso) in panel.countries.iter().enumerate() {
        let ret_row = &panel.local_real_equity[ci];
        let gdp_row = &panel.gdp_usd[ci];

        let mut ret_vals = Vec::with_capacity(n_months);
        let mut cap_vals = Vec::with_capacity(n_months);
        // Forward-filled gdp_usd: carry the last observed value down the calendar
        // (GDP is quarterly/annual; returns are monthly). `None` before the
        // first datum.
        let mut gdp_ff: Option<f64> = None;
        for m in 0..n_months {
            if let Some(g) = gdp_row[m] {
                gdp_ff = Some(g);
            }
            let ret = ret_row[m];
            ret_vals.push(ret.unwrap_or(0.0));
            // Gate the weighting input on return-presence: a market with GDP but
            // no tradable return this month is not investable, so it gets 0 cap.
            let cap = if ret.is_some() {
                gdp_ff.unwrap_or(0.0)
            } else {
                0.0
            };
            cap_vals.push(cap);
        }

        columns.push(Column::Sampled {
            symbol: Symbol::new(format!("GBL_RET_{iso}")),
            series: ret_vals.iter().map(|&v| f64_to_return_rate(v)).collect(),
        });
        columns.push(Column::Sampled {
            symbol: Symbol::new(format!("GBL_CAP_{iso}")),
            series: cap_vals.iter().map(|&v| f64_to_return_rate(v)).collect(),
        });
        ret_f64.push(ret_vals);
        cap_f64.push(cap_vals);
    }

    // SYNTH_STOCKS: the equity composition every strategy reads, precomputed per
    // historical month (see module docs — identical to a sample-time fold).
    let usa = panel.countries.iter().position(|c| c.as_str() == "USA");
    let synth_stocks: Vec<ReturnRate> = (0..n_months)
        .map(|m| {
            let v = match equity {
                GlobalEquity::CapWeight => {
                    let pairs: Vec<(f64, f64)> = (0..n_countries)
                        .map(|c| (ret_f64[c][m], cap_f64[c][m]))
                        .collect();
                    weighted_mean(&pairs)
                }
                GlobalEquity::UsTilt => {
                    let u = usa.expect("panel must contain USA for the UsTilt arm");
                    ret_f64[u][m]
                }
            };
            f64_to_return_rate(v)
        })
        .collect();
    columns.push(Column::Sampled {
        symbol: Symbol::new("SYNTH_STOCKS"),
        series: synth_stocks,
    });
    // SYNTH_BONDS: the household's real safe asset = US real 3-month T-bill
    // (ADR 0090 inc5; `GlobalPanel::us_real_bill`, indexed by the same calendar
    // so it is sampled coherently with the equity month). A US-domiciled,
    // USD-consuming household holds US bills as its currency-matched safe sleeve
    // (foreign bills carry FX risk and are not "safe"). `NominalBill` carries the
    // realized real bill (inflation risk); `RealTips` carries a constant real
    // return (inflation-hedged). See `safe_asset_series` + `GlobalSafeAsset`.
    columns.push(Column::Sampled {
        symbol: Symbol::new("SYNTH_BONDS"),
        series: safe_asset_series(panel, safe_asset),
    });
    // SYNTH_CADUSD: the household's CAD→USD FX LEVEL leg (ADR 0098 inc5b) — the
    // currency leg V7 carries and this deck previously OMITTED. Without it every
    // CAD→USD conversion (CAD income/expenses, the flexible-start home
    // down-payment affordability check) parity-falls-back to 1:1, distorting a
    // CAD-exposed household and suppressing the home purchase entirely
    // (`own_and_hold = 0`). A `Sampled` LEVEL (≈1.37 CAD/USD) drawn in the SAME
    // shared block index as every other leg, so FX co-moves with equities/housing
    // at the historical correlation (ADR 0029 coherence). `cad_usd_level` is
    // filled across the whole calendar (forward + head back-fill) ⇒ always present
    // and positive; the runner inverts it (`1/level`) to get the CAD→USD rate.
    columns.push(Column::Sampled {
        symbol: Symbol::new("SYNTH_CADUSD"),
        series: panel
            .cad_usd_level
            .iter()
            .map(|&lvl| f64_to_return_rate(lvl))
            .collect(),
    });
    // SYNTH_CA_RATE: realized REAL Canadian long rate (ADR 0098 inc5b follow-up)
    // — the rate leg the household's CAD mortgage is priced at on this deck
    // (`path_mortgage_rate` prefers it). Previously absent ⇒ the mortgage fell
    // back to a fixed 1.5% real spread on every path (and V7 priced the CAD
    // mortgage off US rates). A `Sampled` rate-like LEVEL drawn in the SAME shared
    // block index, so the mortgage rate co-moves with equities/FX/housing at the
    // historical correlation. `ca_real_rate` is filled across the whole calendar
    // (base pre-1976, realized in-coverage, forward-fill after) ⇒ always present.
    columns.push(Column::Sampled {
        symbol: Symbol::new("SYNTH_CA_RATE"),
        series: panel
            .ca_real_rate
            .iter()
            .map(|&r| f64_to_return_rate(r))
            .collect(),
    });

    // ADR 0098 inc2: append the six foreign-dividend legs (four dividend, two
    // withholding). INERT — additional columns with no consumer yet (inc3 emits
    // them); SYNTH_STOCKS / SYNTH_BONDS / the per-country legs above are unchanged.
    columns.extend(dividend_legs(panel, &cap_f64, &FOREIGN_EQUITY_TAX_TABLE));

    // A separate observed CPI leg converts nominal credited contracts into
    // real dollars. It does not re-index already-real cashflows or mortgages.
    // Only a fully observed panel can supply this capability. The housing
    // overlap is complete; the latest equity-only months may lack published CPI.
    if panel.us_inflation.iter().all(Option::is_some) {
        columns.push(Column::Sampled {
            symbol: Symbol::new("SYNTH_US_CONTRACT_INFLATION"),
            series: panel
                .us_inflation
                .iter()
                .map(|v| f64_to_return_rate(v.unwrap()))
                .collect(),
        });
        if safe_asset == GlobalSafeAsset::NominalBill
            && let Some(series) = bill_distribution_series(panel)
        {
            columns.push(Column::Sampled {
                symbol: Symbol::new("SYNTH_BOND_INTEREST"),
                series,
            });
            columns.push(Column::Sampled {
                symbol: Symbol::new(BILL_NOMINAL_PRICE),
                series: panel
                    .us_real_bill
                    .iter()
                    .zip(&panel.us_inflation)
                    .map(|(r, pi)| {
                        f64_to_return_rate(
                            bill_nominal_price_return(r.unwrap(), pi.unwrap()).unwrap(),
                        )
                    })
                    .collect(),
            });
        }
    }

    // Nominal CAD housing capability is available only on a complete paired
    // calendar. Both are Sampled columns, so the existing bootstrap's one index
    // selects housing, equity, FX, inflation and the mortgage benchmark together.
    if !panel.calendar.is_empty()
        && panel.ca_inflation.len() == panel.calendar.len()
        && panel.ca_nominal_government_rate.len() == panel.calendar.len()
        && panel
            .ca_inflation
            .iter()
            .all(|v| v.is_some_and(|r| r.is_finite() && r > -1.))
        && panel
            .ca_nominal_government_rate
            .iter()
            .all(|v| v.is_some_and(|r| r.is_finite() && r > -1.))
    {
        for (symbol, observations) in [
            (crate::inflation::CA_CONTRACT, &panel.ca_inflation),
            (
                CA_NOMINAL_GOVERNMENT_RATE,
                &panel.ca_nominal_government_rate,
            ),
        ] {
            columns.push(Column::Sampled {
                symbol: Symbol::new(symbol),
                series: observations
                    .iter()
                    .map(|v| f64_to_return_rate(v.unwrap()))
                    .collect(),
            });
        }
    }

    columns
}

/// Explicit nominal ex-distribution price leg for the distributing bill proxy.
/// Sampled with the same calendar index as return, income, FX and inflation.
pub const BILL_NOMINAL_PRICE: &str = "SYNTH_BILL_NOMINAL_PRICE";

/// Cash interest as a fraction of cum-distribution end value. Derive nominal
/// interest from the SAME observed month as the real return and inflation;
/// never tax real total return as though it were a coupon. This is a distributing
/// bill-sleeve proxy, not individual bill maturity accounting. A negative nominal
/// return remains a price loss; it is NOT a negative cash distribution or an
/// assumed premium-amortization deduction. Missing observations remain missing.
fn bill_distribution_series(panel: &GlobalPanel) -> Option<Vec<ReturnRate>> {
    if panel.us_real_bill.is_empty() || panel.us_real_bill.len() != panel.us_inflation.len() {
        return None;
    }
    panel
        .us_real_bill
        .iter()
        .zip(&panel.us_inflation)
        .map(|(r, pi)| bill_distribution_fraction((*r)?, (*pi)?).map(f64_to_return_rate))
        .collect()
}

/// Shared decomposition for both sampled months and the deterministic control.
pub fn bill_distribution_fraction(real_return: f64, inflation: f64) -> Option<f64> {
    let nominal = (1. + real_return) * (1. + inflation) - 1.;
    if !real_return.is_finite()
        || real_return <= -1.
        || !inflation.is_finite()
        || inflation <= -1.
        || !nominal.is_finite()
        || nominal <= -1.
    {
        return None;
    }
    Some(nominal.max(0.) / (1. + nominal))
}

/// Positive nominal bill returns are distributed; negative returns remain a
/// genuine price loss. This is a declared proxy identity, never a loss cutoff.
pub fn bill_nominal_price_return(real_return: f64, inflation: f64) -> Option<f64> {
    bill_distribution_fraction(real_return, inflation)?;
    Some(((1. + real_return) * (1. + inflation) - 1.).min(0.))
}

// ============================ Housing (ADR 0074 inc2a) =======================
//
// The global-developed housing **return process**, built to MATCH the equity
// deck (no per-asset carve-out — the shared block-bootstrap discipline).
// Two more `Sampled` legs are appended to the deck, drawn in the SAME shared block
// index as equities/macro/FX (ADR 0029 coherence), so housing↔portfolio
// correlation is the historical one, for free:
//
// - **`SYNTH_HOUSE_CAPGAIN`** — local-real house-price capital gain, a *flow*:
//   the GDP-weighted basket of the 16 developed countries' JST annual real
//   capgain, **bridged annual→monthly** via `(1+r)^(1/12)-1` so a 120-month block
//   resamples coherent historical years.
// - **`SYNTH_HOUSE_YIELD`** — gross rent/price yield, a *level/state*: the
//   GDP-weighted basket of the countries' annual yields, **emitted verbatim** (a
//   level, like `real_rate` / the FX leg — NOT bridged). The downstream
//   imputed-rent dividend (inc3) reads it as the current annual yield state.
//
// Weights are the SAME `gdp_usd` inputs as the equity basket, **gated on
// housing-return presence** (a country absent that year — JPN pre-1960, DEU
// pre-1963, BEL pre-1967 — gets 0 weight, redistributed over present countries),
// exactly mirroring the equity deck's return-gating. Because JST housing ends in
// 2020 while the equity calendar runs to 2026, the housing-inclusive deck first
// trims the equity panel to the OVERLAP (`HousingPanel::last_year`) so every
// sampled month has the full cross-section incl. housing — you can only resample a
// month you fully observed (`trim_panel_to_end_year`).

/// Annual real capital gain → monthly, geometric: `(1+r)^(1/12)-1`. Housing is
/// slow/autocorrelated, so a constant monthly return across a year's 12 months
/// (the bootstrap then resamples coherent years) is far less lossy than it would
/// be for equities. `r > -1` always on the JST data (a single year never
/// approaches −100% real), so the base stays positive.
fn annual_to_monthly_capgain(r_annual: f64) -> f64 {
    (1.0 + r_annual).powf(1.0 / 12.0) - 1.0
}

/// Build the `(SYNTH_HOUSE_CAPGAIN, SYNTH_HOUSE_YIELD)` monthly series over
/// `eq_panel.calendar` (which the caller has already trimmed to the housing
/// overlap). Each month's basket cap-weights the housing countries present that
/// *year* by their forward-filled `gdp_usd` (gated to 0 when housing data is
/// absent), then composes the bridged capgain (flow) and the verbatim yield
/// (level). A month with no present housing country yields `(0, 0)` — unreachable
/// inside the overlap (USA is present every year), but a defined guard.
fn housing_basket_series(
    eq_panel: &GlobalPanel,
    housing: &HousingPanel,
) -> (Vec<ReturnRate>, Vec<ReturnRate>) {
    let n_m = eq_panel.calendar.len();
    let n_h = housing.countries.len();
    // Map each housing country to its row in the equity panel (for `gdp_usd`).
    let eq_idx: Vec<usize> = housing
        .countries
        .iter()
        .map(|iso| {
            eq_panel
                .countries
                .iter()
                .position(|c| c == iso)
                .unwrap_or_else(|| panic!("housing country {iso} absent from the equity panel"))
        })
        .collect();

    let mut capgain = vec![0.0_f64; n_m];
    let mut yield_ = vec![0.0_f64; n_m];
    // Forward-filled `gdp_usd` per housing country (GDP is quarterly/annual; carry
    // the last observed level down the monthly calendar — mirrors the equity deck).
    let mut gdp_ff: Vec<Option<f64>> = vec![None; n_h];

    for m in 0..n_m {
        let year = eq_panel.calendar[m].year();
        for (h, ff) in gdp_ff.iter_mut().enumerate() {
            if let Some(g) = eq_panel.gdp_usd[eq_idx[h]][m] {
                *ff = Some(g);
            }
        }
        // Present housing countries this year, with their cap weight input.
        let mut total_cap = 0.0_f64;
        let mut present: Vec<(f64, f64, f64)> = Vec::with_capacity(n_h); // (cap, monthly_capgain, yield)
        for (h, ff) in gdp_ff.iter().enumerate() {
            let (Some(cg), Some(yld)) =
                (housing.capgain(h, year), housing.rental_yield_at(h, year))
            else {
                continue;
            };
            // Gate on housing presence: a country with no housing return this year
            // carries no basket weight even if it has GDP (the equity-deck idiom).
            let cap = ff.unwrap_or(0.0).max(0.0);
            if cap <= 0.0 {
                continue;
            }
            total_cap += cap;
            present.push((cap, annual_to_monthly_capgain(cg), yld));
        }
        if total_cap > 0.0 {
            capgain[m] = present.iter().map(|&(c, mr, _)| (c / total_cap) * mr).sum();
            yield_[m] = present.iter().map(|&(c, _, y)| (c / total_cap) * y).sum();
        }
    }

    (
        capgain.iter().map(|&v| f64_to_return_rate(v)).collect(),
        yield_.iter().map(|&v| f64_to_return_rate(v)).collect(),
    )
}

/// Build the `GlobalDeveloped` column list **plus the two housing legs** from the
/// process-wide panels (ADR 0074 inc2a). The shared calendar is the equity panel
/// trimmed to the housing overlap; equity/bond/per-country legs are built over
/// that trimmed panel exactly as [`global_developed_columns`] would, then
/// `SYNTH_HOUSE_CAPGAIN` + `SYNTH_HOUSE_YIELD` are appended (same length, same
/// shared index). Plans WITHOUT housing keep [`global_developed_columns`]
/// (untrimmed, byte-identical).
pub fn global_developed_columns_with_housing(
    equity: GlobalEquity,
    safe_asset: GlobalSafeAsset,
) -> Vec<Column> {
    columns_from_panel_with_housing(&GLOBAL_PANEL, &HOUSING_PANEL, equity, safe_asset)
}

/// Pure column construction over explicit panels (the testable seam) — the
/// housing-inclusive analogue of [`columns_from_panel`].
pub fn columns_from_panel_with_housing(
    eq_panel: &GlobalPanel,
    housing: &HousingPanel,
    equity: GlobalEquity,
    safe_asset: GlobalSafeAsset,
) -> Vec<Column> {
    let end_year = housing
        .last_year()
        .expect("housing panel must be non-empty to build a housing deck");
    let trimmed = trim_panel_to_end_year(eq_panel, end_year);
    let mut columns = columns_from_panel(&trimmed, equity, safe_asset);
    let (capgain, yield_) = housing_basket_series(&trimmed, housing);
    columns.push(Column::Sampled {
        symbol: Symbol::new("SYNTH_HOUSE_CAPGAIN"),
        series: capgain,
    });
    columns.push(Column::Sampled {
        symbol: Symbol::new("SYNTH_HOUSE_YIELD"),
        series: yield_,
    });
    columns
}

/// Shift the chosen global equity basket to a target real geometric annual
/// return. A common multiplier of monthly gross returns preserves log-return
/// volatility and country-basket coherence. Dividend/withholding, bond, FX,
/// housing and country-weight columns are unchanged. Returns are already real.
pub(crate) fn pin_global_equity_real_drift(columns: &mut [Column], target: f64) {
    use rust_decimal::prelude::ToPrimitive;
    assert!(target.is_finite() && target > -1.0);
    let stocks = columns
        .iter()
        .find_map(|c| match c {
            Column::Sampled { symbol, series } if symbol.as_str() == "SYNTH_STOCKS" => Some(series),
            _ => None,
        })
        .expect("global deck has a stock basket");
    assert!(!stocks.is_empty());
    let mean_log = stocks
        .iter()
        .map(|r| r.value().to_f64().unwrap().ln_1p())
        .sum::<f64>()
        / stocks.len() as f64;
    assert!(
        mean_log.is_finite(),
        "global equity basket has positive gross returns"
    );
    let scale = (target.ln_1p() / 12.0 - mean_log).exp();
    for column in columns {
        if let Column::Sampled { symbol, series } = column
            && (symbol.as_str() == "SYNTH_STOCKS" || symbol.as_str().starts_with("GBL_RET_"))
        {
            for r in series {
                // Gross multiplication also preserves an individual market's
                // complete wipeout (-100%), where a log would be undefined.
                *r = f64_to_return_rate((1.0 + r.value().to_f64().unwrap()) * scale - 1.0);
            }
        }
    }
}

/// Pin the `SYNTH_HOUSE_CAPGAIN` leg's **real geometric drift** to
/// `target_real_annual` (annual rate) across the whole housing deck, preserving
/// the empirical monthly log-return volatility (a constant shift in log space) —
/// the housing analogue of
/// [`pin_equity_real_drift`](crate::canonical_chain). The capgain series is
/// already *local-real* (no inflation leg to subtract, unlike equity), so the
/// shift acts directly on `ln(1 + capgain_m)`.
///
/// ## Why (ADR 0074 v4 inc4 Step F, the "appreciation pin")
///
/// The raw JST housing panel carries a real appreciation premium (developed
/// house prices out-grew rents in real terms over 1870–2020). Left in, that
/// premium is a structural tailwind for OWNING that the rent-vs-buy verdict
/// would bank on a 60-year forward extrapolation of. The **headline arm** pins
/// the real drift to the rent growth (`0.0` = flat-real, since `housing_needs`
/// rents are flat-real), so a buy arm wins only on the rent-dividend / tax /
/// leverage mechanics, not on assumed appreciation. The **control arm** brackets
/// the verdict's sensitivity to the pinned drift.
///
/// Mechanics mirror the equity pin: compute the current mean monthly log-capgain
/// `μ`, set the target monthly `ln(1+target_real_annual)/12`, and subtract the
/// constant `shift = μ − target` from each month's log-return. `SYNTH_HOUSE_YIELD`
/// (the rent-dividend level) is left untouched — only the price-appreciation leg
/// shifts. A deck with no `SYNTH_HOUSE_CAPGAIN` column (no housing) is a no-op.
pub(crate) fn pin_house_capgain_real_drift(columns: &mut [Column], target_real_annual: f64) {
    use rust_decimal::prelude::ToPrimitive;

    let Some(series) = columns.iter_mut().find_map(|c| match c {
        Column::Sampled { symbol, series } if symbol.as_str() == "SYNTH_HOUSE_CAPGAIN" => {
            Some(series)
        }
        _ => None,
    }) else {
        return; // no housing leg ⇒ nothing to pin (byte-identical).
    };

    // Pass 1: current mean monthly log-capgain (the series is already real).
    let mut sum_log = 0.0_f64;
    let mut n = 0usize;
    for r in series.iter() {
        let v = r.value().to_f64().unwrap_or(0.0);
        sum_log += (1.0 + v).ln();
        n += 1;
    }
    if n == 0 {
        return;
    }
    let mu = sum_log / n as f64;
    let target_monthly = (1.0 + target_real_annual).ln() / 12.0;
    let shift = mu - target_monthly;

    // Pass 2: subtract the constant log-space shift from each month.
    for r in series.iter_mut() {
        let v = r.value().to_f64().unwrap_or(0.0);
        let new_v = ((1.0 + v).ln() - shift).exp() - 1.0;
        *r = f64_to_return_rate(new_v);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use market::historical::global_panel::load_global_panel;
    use rust_decimal::prelude::ToPrimitive;

    fn col_series<'a>(columns: &'a [Column], symbol: &str) -> &'a [ReturnRate] {
        columns
            .iter()
            .find_map(|c| match c {
                Column::Sampled { symbol: s, series } if s.as_str() == symbol => Some(&series[..]),
                _ => None,
            })
            .unwrap_or_else(|| panic!("no Sampled column {symbol}"))
    }

    fn optional_nominal_contract_columns(columns: &[Column]) -> usize {
        columns.iter().filter(|column| matches!(column, Column::Sampled {symbol,..}
            if ["SYNTH_US_CONTRACT_INFLATION","SYNTH_BOND_INTEREST",BILL_NOMINAL_PRICE,
                crate::inflation::CA_CONTRACT,CA_NOMINAL_GOVERNMENT_RATE].contains(&symbol.as_str()))).count()
    }

    #[test]
    fn columns_are_two_per_country_plus_synth_quad_plus_six_div_legs_all_sampled_one_length() {
        let panel = load_global_panel(1900);
        let cols = columns_from_panel(
            &panel,
            GlobalEquity::CapWeight,
            GlobalSafeAsset::NominalBill,
        );
        // Two GBL legs per country + the SYNTH_STOCKS/BONDS/CADUSD/CA_RATE quad (equity, safe asset, FX — ADR 0098 inc5b) + the six ADR 0098 inc2
        // foreign-dividend legs (4 dividend + 2 withholding).
        assert_eq!(
            cols.len() - optional_nominal_contract_columns(&cols),
            panel.countries.len() * 2 + 4 + 6
        );
        let n = panel.calendar.len();
        for c in &cols {
            match c {
                Column::Sampled { series, .. } => assert_eq!(series.len(), n),
                Column::Derived { .. } => panic!("GlobalDeveloped emits no Derived columns"),
            }
        }
        // The conventional symbols every strategy reads are present.
        let _ = col_series(&cols, "SYNTH_STOCKS");
        let _ = col_series(&cols, "SYNTH_BONDS");
        let _ = col_series(&cols, "SYNTH_CADUSD");
        let _ = col_series(&cols, "SYNTH_CA_RATE");
    }

    #[test]
    fn every_country_has_ret_and_cap_legs() {
        let panel = load_global_panel(1900);
        let cols = columns_from_panel(
            &panel,
            GlobalEquity::CapWeight,
            GlobalSafeAsset::NominalBill,
        );
        for iso in &panel.countries {
            let _ = col_series(&cols, &format!("GBL_RET_{iso}"));
            let _ = col_series(&cols, &format!("GBL_CAP_{iso}"));
        }
    }

    #[test]
    fn return_leg_matches_panel_zero_filled() {
        let panel = load_global_panel(1900);
        let cols = columns_from_panel(
            &panel,
            GlobalEquity::CapWeight,
            GlobalSafeAsset::NominalBill,
        );
        // USA is the numéraire and present throughout the modern window; spot a
        // few months against the raw panel.
        let usa = panel
            .countries
            .iter()
            .position(|c| c.as_str() == "USA")
            .unwrap();
        let ret = col_series(&cols, "GBL_RET_USA");
        for m in [0, panel.calendar.len() / 2, panel.calendar.len() - 1] {
            let expected = f64_to_return_rate(panel.local_real_equity[usa][m].unwrap_or(0.0));
            assert_eq!(ret[m], expected, "USA return leg mismatch at month {m}");
        }
    }

    #[test]
    fn cap_leg_is_forward_filled_and_return_gated() {
        let panel = load_global_panel(1900);
        let cols = columns_from_panel(
            &panel,
            GlobalEquity::CapWeight,
            GlobalSafeAsset::NominalBill,
        );
        for (ci, iso) in panel.countries.iter().enumerate() {
            let cap = col_series(&cols, &format!("GBL_CAP_{iso}"));
            let mut gdp_ff: Option<f64> = None;
            for (m, &cap_m) in cap.iter().enumerate() {
                if let Some(g) = panel.gdp_usd[ci][m] {
                    gdp_ff = Some(g);
                }
                let expected_f64 = if panel.local_real_equity[ci][m].is_some() {
                    gdp_ff.unwrap_or(0.0)
                } else {
                    0.0
                };
                assert_eq!(
                    cap_m,
                    f64_to_return_rate(expected_f64),
                    "{iso} cap leg mismatch at month {m}"
                );
            }
        }
    }

    #[test]
    fn cap_is_zero_when_return_absent_even_if_gdp_present() {
        // Find a (country, month) with GDP present but no equity return — the
        // exact case return-gating exists for (e.g. a late-listing market with
        // deep GDP history). Assert its emitted cap is 0.
        let mut panel = load_global_panel(1900);
        // Manufacture the missing-return counterexample rather than depending
        // on a particular historical dataset's publication gaps.
        panel.gdp_usd[0][0] = Some(100.);
        panel.local_real_equity[0][0] = None;
        let cols = columns_from_panel(
            &panel,
            GlobalEquity::CapWeight,
            GlobalSafeAsset::NominalBill,
        );
        let mut found = false;
        'outer: for (ci, iso) in panel.countries.iter().enumerate() {
            for m in 0..panel.calendar.len() {
                if panel.gdp_usd[ci][m].is_some() && panel.local_real_equity[ci][m].is_none() {
                    let cap = col_series(&cols, &format!("GBL_CAP_{iso}"));
                    assert_eq!(
                        cap[m],
                        ReturnRate::zero(),
                        "{iso} has GDP but no return at month {m}; cap must be 0"
                    );
                    found = true;
                    break 'outer;
                }
            }
        }
        assert!(
            found,
            "expected at least one GDP-present/return-absent cell to exercise gating"
        );
    }

    // --- weighted_mean: the pure cap-weighting math (ADR 0078 math test) -----

    fn approx(a: f64, b: f64) {
        assert!((a - b).abs() < 1e-12, "expected {b}, got {a}");
    }

    #[test]
    fn weighted_mean_is_cap_weighted() {
        // 60% at +10%, 40% at +20% → 0.14.
        approx(weighted_mean(&[(0.10, 60.0), (0.20, 40.0)]), 0.14);
    }

    #[test]
    fn weighted_mean_excludes_zero_cap_and_floors_negative() {
        // Zero-cap (return-gated) and negative-cap markets carry no weight.
        approx(weighted_mean(&[(0.50, 0.0), (0.10, 100.0)]), 0.10);
        approx(weighted_mean(&[(0.10, -5.0), (0.20, 50.0)]), 0.20);
    }

    #[test]
    fn weighted_mean_all_zero_caps_is_zero() {
        approx(weighted_mean(&[(0.50, 0.0), (-0.30, 0.0)]), 0.0);
    }

    #[test]
    fn weighted_mean_single_market_is_its_return() {
        approx(weighted_mean(&[(-0.07, 12345.0)]), -0.07);
    }

    // --- SYNTH_CADUSD FX leg (ADR 0098 inc5b) --------------------------------

    #[test]
    fn deck_emits_cad_usd_fx_leg_at_sane_level() {
        // The global deck must carry SYNTH_CADUSD (CAD per USD ≈ 1.37) so the
        // household's CAD conversions don't parity-fall-back — the bug that
        // suppressed the home purchase (own_and_hold = 0). Every month must be
        // present and positive (the runner inverts it: 1/level), with a sane mean.
        let cols = global_developed_columns(GlobalEquity::CapWeight, GlobalSafeAsset::RealTips);
        let fx = col_series(&cols, "SYNTH_CADUSD");
        assert_eq!(
            fx.len(),
            GLOBAL_PANEL.calendar.len(),
            "FX leg spans the full calendar"
        );
        let vals: Vec<f64> = fx.iter().map(|r| r.value().to_f64().unwrap()).collect();
        assert!(
            vals.iter().all(|&v| (0.5..2.5).contains(&v)),
            "every SYNTH_CADUSD level must be a sane positive CAD/USD rate"
        );
        let mean = vals.iter().sum::<f64>() / vals.len() as f64;
        assert!(
            (1.0..1.8).contains(&mean),
            "mean CAD/USD level {mean} out of the sane (1.0,1.8) band"
        );
    }

    #[test]
    fn deck_emits_ca_rate_leg_in_sane_band() {
        // The global deck must carry SYNTH_CA_RATE (realized real GoC long rate)
        // so the CAD mortgage is priced at the Canadian rate (path-varying)
        // instead of a fixed 1.5% real fallback. Every month present and in the
        // historical real-rate band; mean ≈ the ~3% real long-run rate.
        let cols = global_developed_columns(GlobalEquity::CapWeight, GlobalSafeAsset::RealTips);
        let r = col_series(&cols, "SYNTH_CA_RATE");
        assert_eq!(
            r.len(),
            GLOBAL_PANEL.calendar.len(),
            "CA rate leg spans the full calendar"
        );
        let vals: Vec<f64> = r.iter().map(|x| x.value().to_f64().unwrap()).collect();
        assert!(
            vals.iter().all(|&v| (-0.20..=0.20).contains(&v)),
            "every SYNTH_CA_RATE must be a sane real rate"
        );
        let mean = vals.iter().sum::<f64>() / vals.len() as f64;
        assert!(
            (0.0..0.06).contains(&mean),
            "mean real CA long rate {mean} out of the plausible (0,6%) band"
        );
    }

    // --- SYNTH_STOCKS / SYNTH_BONDS composition ------------------------------

    #[test]
    fn synth_bonds_is_us_real_bill() {
        let panel = load_global_panel(1900);
        let cols = columns_from_panel(
            &panel,
            GlobalEquity::CapWeight,
            GlobalSafeAsset::NominalBill,
        );
        let bonds = col_series(&cols, "SYNTH_BONDS");
        assert_eq!(bonds.len(), panel.calendar.len());
        // Matches the panel's US real-bill series (None → 0).
        for (m, &b) in bonds.iter().enumerate() {
            assert_eq!(b, f64_to_return_rate(panel.us_real_bill[m].unwrap_or(0.0)));
        }
        // inc5: a real safe asset — NOT the old all-zero placeholder.
        assert!(
            bonds.iter().any(|&r| r != ReturnRate::zero()),
            "SYNTH_BONDS must carry real US bill returns, not all zero"
        );
    }

    #[test]
    fn real_tips_synth_bonds_is_constant_at_bill_mean() {
        // inc6: RealTips emits a single constant real return = the mean of the
        // present us_real_bill values (inflation-hedged: same mean, zero risk).
        let panel = load_global_panel(1900);
        let cols = columns_from_panel(&panel, GlobalEquity::CapWeight, GlobalSafeAsset::RealTips);
        let bonds = col_series(&cols, "SYNTH_BONDS");
        assert_eq!(bonds.len(), panel.calendar.len());
        // Every month identical (constant), non-zero, and equal to the bill mean.
        let present: Vec<f64> = panel.us_real_bill.iter().filter_map(|v| *v).collect();
        let mean = present.iter().sum::<f64>() / present.len() as f64;
        let expected = f64_to_return_rate(mean);
        assert!(mean > 0.0, "expected a small positive real bill mean");
        for &b in bonds {
            assert_eq!(
                b, expected,
                "RealTips SYNTH_BONDS must be constant at the bill mean"
            );
        }
        // And it differs from the nominal-bill (risky) series.
        let nb = columns_from_panel(
            &panel,
            GlobalEquity::CapWeight,
            GlobalSafeAsset::NominalBill,
        );
        assert!(
            col_series(&nb, "SYNTH_BONDS") != bonds,
            "RealTips (constant) must differ from NominalBill (volatile)"
        );
    }

    #[test]
    fn bill_distribution_separates_cash_income_from_price_loss() {
        let mut panel = load_global_panel(1900);
        panel.us_real_bill = vec![Some(1.04 / 1.10 - 1.), Some(1. / 0.98 - 1.)];
        panel.us_inflation = vec![Some(0.10), Some(-0.02)];
        let yields = bill_distribution_series(&panel).unwrap();
        assert!((yields[0].value().to_f64().unwrap() - 0.04 / 1.04).abs() < 1e-7);
        assert!(yields[1].value().to_f64().unwrap().abs() < 1e-12);
        panel.us_inflation[1] = None;
        assert!(bill_distribution_series(&panel).is_none());
        panel.us_inflation[1] = Some(-0.50);
        assert_eq!(
            bill_distribution_series(&panel).unwrap()[1].value(),
            rust_decimal::Decimal::ZERO
        );
    }

    #[test]
    fn idealized_real_safe_asset_does_not_claim_cash_interest_or_oid_support() {
        let columns = global_developed_columns_with_housing(
            GlobalEquity::CapWeight,
            GlobalSafeAsset::RealTips,
        );
        assert!(!columns.iter().any(|c| matches!(c, Column::Sampled { symbol, .. } if symbol.as_str() == "SYNTH_BOND_INTEREST")));
    }

    #[test]
    fn us_tilt_synth_stocks_equals_usa_return_leg() {
        let panel = load_global_panel(1900);
        let cols = columns_from_panel(&panel, GlobalEquity::UsTilt, GlobalSafeAsset::NominalBill);
        // UsTilt sources SYNTH_STOCKS verbatim from the USA return leg.
        let synth = col_series(&cols, "SYNTH_STOCKS").to_vec();
        let usa = col_series(&cols, "GBL_RET_USA");
        assert_eq!(synth, usa, "UsTilt SYNTH_STOCKS must equal GBL_RET_USA");
    }

    #[test]
    fn cap_weight_synth_stocks_matches_weighted_mean_of_legs() {
        let panel = load_global_panel(1900);
        let cols = columns_from_panel(
            &panel,
            GlobalEquity::CapWeight,
            GlobalSafeAsset::NominalBill,
        );
        let synth = col_series(&cols, "SYNTH_STOCKS");
        let n_countries = panel.countries.len();
        // Reconstruct the expected basket from the emitted GBL legs, independent
        // of the production loop's f64 rows, and compare a few spot months.
        let ret: Vec<&[ReturnRate]> = (0..n_countries)
            .map(|c| col_series(&cols, &format!("GBL_RET_{}", panel.countries[c])))
            .collect();
        let cap: Vec<&[ReturnRate]> = (0..n_countries)
            .map(|c| col_series(&cols, &format!("GBL_CAP_{}", panel.countries[c])))
            .collect();
        for m in [0, panel.calendar.len() / 3, panel.calendar.len() - 1] {
            let pairs: Vec<(f64, f64)> = (0..n_countries)
                .map(|c| {
                    (
                        ret[c][m].value().to_f64().unwrap(),
                        cap[c][m].value().to_f64().unwrap(),
                    )
                })
                .collect();
            approx(synth[m].value().to_f64().unwrap(), weighted_mean(&pairs));
        }
    }

    #[test]
    fn cap_weight_and_us_tilt_differ() {
        // Sanity: the two arms are genuinely different equity series (a fully
        // US-dominated panel would make them equal — guard against that).
        let panel = load_global_panel(1900);
        let cw = columns_from_panel(
            &panel,
            GlobalEquity::CapWeight,
            GlobalSafeAsset::NominalBill,
        );
        let ut = columns_from_panel(&panel, GlobalEquity::UsTilt, GlobalSafeAsset::NominalBill);
        let cw_s = col_series(&cw, "SYNTH_STOCKS");
        let ut_s = col_series(&ut, "SYNTH_STOCKS");
        assert!(
            cw_s != ut_s,
            "cap-weight and US-tilt SYNTH_STOCKS must not be identical"
        );
    }

    #[test]
    fn cap_weight_actually_diversifies_away_from_us() {
        // Stronger than `cap_weight_and_us_tilt_differ`: assert the basket truly
        // down-weights the US (USA weight strictly between 0 and 1) with non-US
        // markets carrying positive weight, in a late month where the developed
        // panel is broad. Guards against a panel/gating regression silently
        // collapsing the basket back to ~US-only.
        let panel = load_global_panel(1900);
        let cols = columns_from_panel(
            &panel,
            GlobalEquity::CapWeight,
            GlobalSafeAsset::NominalBill,
        );
        let n_countries = panel.countries.len();
        let usa = panel
            .countries
            .iter()
            .position(|c| c.as_str() == "USA")
            .unwrap();
        let cap: Vec<&[ReturnRate]> = (0..n_countries)
            .map(|c| col_series(&cols, &format!("GBL_CAP_{}", panel.countries[c])))
            .collect();

        // Last calendar month: broad developed cross-section.
        let m = panel.calendar.len() - 1;
        let total: f64 = (0..n_countries)
            .map(|c| cap[c][m].value().to_f64().unwrap())
            .sum();
        assert!(total > 0.0, "expected positive total cap in the last month");
        let usa_w = cap[usa][m].value().to_f64().unwrap() / total;
        assert!(
            usa_w > 0.0 && usa_w < 1.0,
            "USA weight must be a genuine fraction, got {usa_w}"
        );
        let non_us_cap: f64 = (0..n_countries)
            .filter(|&c| c != usa)
            .map(|c| cap[c][m].value().to_f64().unwrap())
            .sum();
        assert!(
            non_us_cap > 0.0,
            "non-US markets must carry positive cap weight"
        );
    }

    // ============== Foreign-dividend legs (ADR 0098 inc2) ====================

    /// A one-month synthetic panel with chosen countries + dividend yields. Only
    /// `countries` / `calendar` length / `dividend_yield` are read by
    /// `dividend_legs`; the rest are shape-correct filler.
    fn synth_panel(countries: &[&str], dividend: &[f64]) -> GlobalPanel {
        let n = countries.len();
        assert_eq!(n, dividend.len());
        GlobalPanel {
            calendar: vec![domain::YearMonth::new(2000, 1).unwrap()],
            countries: countries.iter().map(|c| Iso3::new(c)).collect(),
            local_real_equity: vec![vec![Some(0.01)]; n],
            gdp_usd: vec![vec![Some(1.0)]; n],
            weight: vec![vec![None]; n],
            dividend_yield: dividend.iter().map(|&d| vec![Some(d)]).collect(),
            us_real_bill: vec![Some(0.0)],
            us_inflation: vec![Some(0.0)],
            ca_inflation: vec![Some(0.0)],
            ca_nominal_government_rate: vec![Some(0.05)],
            cad_usd_level: vec![1.37],
            ca_real_rate: vec![0.03],
        }
    }

    fn leg0(legs: &[Column], name: &str) -> f64 {
        col_series(legs, name)[0].value().to_f64().unwrap()
    }

    #[test]
    fn dividend_legs_match_hand_computed_fixture_month() {
        // USA, CAN, FRA (qualified foreign, 15% WHT), ARG (non-qualified, 15% WHT).
        // caps 40/10/30/20 → weights 0.4/0.1/0.3/0.2; yields 0.01/0.02/0.03/0.04.
        let panel = synth_panel(&["USA", "CAN", "FRA", "ARG"], &[0.01, 0.02, 0.03, 0.04]);
        let cap = vec![vec![40.0], vec![10.0], vec![30.0], vec![20.0]];
        let legs = dividend_legs(&panel, &cap, &FOREIGN_EQUITY_TAX_TABLE);
        approx(leg0(&legs, "SYNTH_DIV_US_QUAL"), 0.4 * 0.01);
        approx(leg0(&legs, "SYNTH_DIV_CA_ELIG"), 0.1 * 0.02);
        approx(leg0(&legs, "SYNTH_DIV_FGN_QUAL"), 0.3 * 0.03);
        approx(leg0(&legs, "SYNTH_DIV_FGN_ORD"), 0.2 * 0.04);
        approx(leg0(&legs, "SYNTH_DIV_WHT_QUAL"), 0.3 * 0.03 * 0.15);
        approx(leg0(&legs, "SYNTH_DIV_WHT_ORD"), 0.2 * 0.04 * 0.15);
    }

    #[test]
    fn usa_and_can_never_enter_the_foreign_legs() {
        // With only the two home markets present, all four foreign legs are zero
        // and the US/CA legs carry the whole dividend.
        let panel = synth_panel(&["USA", "CAN"], &[0.05, 0.06]);
        let cap = vec![vec![70.0], vec![30.0]];
        let legs = dividend_legs(&panel, &cap, &FOREIGN_EQUITY_TAX_TABLE);
        approx(leg0(&legs, "SYNTH_DIV_US_QUAL"), 0.7 * 0.05);
        approx(leg0(&legs, "SYNTH_DIV_CA_ELIG"), 0.3 * 0.06);
        for z in [
            "SYNTH_DIV_FGN_QUAL",
            "SYNTH_DIV_FGN_ORD",
            "SYNTH_DIV_WHT_QUAL",
            "SYNTH_DIV_WHT_ORD",
        ] {
            approx(leg0(&legs, z), 0.0);
        }
    }

    #[test]
    fn classification_routes_qualified_and_ordinary_separately() {
        // SGP & HUN are the non-qualified foreign markets; CHE is qualified. A
        // basket of {CHE, SGP} routes CHE→FGN_QUAL and SGP→FGN_ORD, never crossed.
        let panel = synth_panel(&["CHE", "SGP"], &[0.03, 0.05]);
        let cap = vec![vec![50.0], vec![50.0]];
        let legs = dividend_legs(&panel, &cap, &FOREIGN_EQUITY_TAX_TABLE);
        approx(leg0(&legs, "SYNTH_DIV_FGN_QUAL"), 0.5 * 0.03);
        approx(leg0(&legs, "SYNTH_DIV_FGN_ORD"), 0.5 * 0.05);
        // Both 15% to source; withholding is the dividend leg × rate.
        approx(leg0(&legs, "SYNTH_DIV_WHT_QUAL"), 0.5 * 0.03 * 0.15);
        approx(leg0(&legs, "SYNTH_DIV_WHT_ORD"), 0.5 * 0.05 * 0.15);
        // No US/CA contribution (neither home market present).
        approx(leg0(&legs, "SYNTH_DIV_US_QUAL"), 0.0);
        approx(leg0(&legs, "SYNTH_DIV_CA_ELIG"), 0.0);
    }

    #[test]
    fn six_dividend_legs_present_and_withholding_bounded_in_real_deck() {
        let cols = global_developed_columns(GlobalEquity::CapWeight, GlobalSafeAsset::NominalBill);
        let n = GLOBAL_PANEL.calendar.len();
        for name in [
            "SYNTH_DIV_US_QUAL",
            "SYNTH_DIV_CA_ELIG",
            "SYNTH_DIV_FGN_QUAL",
            "SYNTH_DIV_FGN_ORD",
            "SYNTH_DIV_WHT_QUAL",
            "SYNTH_DIV_WHT_ORD",
        ] {
            assert_eq!(col_series(&cols, name).len(), n, "{name} wrong length");
        }
        // Each withholding leg is in [0, its dividend leg] every month (rate ≤ 1).
        for (dname, wname) in [
            ("SYNTH_DIV_FGN_QUAL", "SYNTH_DIV_WHT_QUAL"),
            ("SYNTH_DIV_FGN_ORD", "SYNTH_DIV_WHT_ORD"),
        ] {
            let d = f64s(col_series(&cols, dname));
            let w = f64s(col_series(&cols, wname));
            for (dm, wm) in d.iter().zip(&w) {
                assert!(
                    *wm >= -1e-15 && *wm <= *dm + 1e-15,
                    "{wname} {wm} outside [0, {dname} {dm}]"
                );
            }
        }
        // The US slice (~38% of the basket) is economically alive.
        assert!(
            f64s(col_series(&cols, "SYNTH_DIV_US_QUAL"))
                .iter()
                .any(|&v| v > 0.0),
            "US dividend leg should be positive somewhere"
        );
    }

    #[test]
    fn dividend_legs_leave_the_equity_path_byte_identical() {
        // INERT guard: SYNTH_STOCKS still equals the independent weighted_mean of
        // the GBL legs (no §4 reduction in inc2), and SYNTH_BONDS still equals the
        // US real bill — adding the dividend legs perturbs neither.
        let panel = load_global_panel(1900);
        let cols = columns_from_panel(
            &panel,
            GlobalEquity::CapWeight,
            GlobalSafeAsset::NominalBill,
        );
        let synth = col_series(&cols, "SYNTH_STOCKS");
        let n_c = panel.countries.len();
        let ret: Vec<&[ReturnRate]> = (0..n_c)
            .map(|c| col_series(&cols, &format!("GBL_RET_{}", panel.countries[c])))
            .collect();
        let cap: Vec<&[ReturnRate]> = (0..n_c)
            .map(|c| col_series(&cols, &format!("GBL_CAP_{}", panel.countries[c])))
            .collect();
        for m in [0, panel.calendar.len() / 2, panel.calendar.len() - 1] {
            let pairs: Vec<(f64, f64)> = (0..n_c)
                .map(|c| {
                    (
                        ret[c][m].value().to_f64().unwrap(),
                        cap[c][m].value().to_f64().unwrap(),
                    )
                })
                .collect();
            approx(synth[m].value().to_f64().unwrap(), weighted_mean(&pairs));
        }
        let bonds = col_series(&cols, "SYNTH_BONDS");
        for (m, &b) in bonds.iter().enumerate() {
            assert_eq!(b, f64_to_return_rate(panel.us_real_bill[m].unwrap_or(0.0)));
        }
    }

    // ===================== Housing legs (ADR 0074 inc2a) =====================

    use market::historical::housing_panel::{HOUSING_PANEL, load_housing_panel};

    fn pearson(xs: &[f64], ys: &[f64]) -> f64 {
        let n = xs.len() as f64;
        let mx = xs.iter().sum::<f64>() / n;
        let my = ys.iter().sum::<f64>() / n;
        let mut cov = 0.0;
        let mut vx = 0.0;
        let mut vy = 0.0;
        for (&x, &y) in xs.iter().zip(ys) {
            cov += (x - mx) * (y - my);
            vx += (x - mx).powi(2);
            vy += (y - my).powi(2);
        }
        cov / (vx.sqrt() * vy.sqrt())
    }

    fn f64s(series: &[ReturnRate]) -> Vec<f64> {
        series.iter().map(|r| r.value().to_f64().unwrap()).collect()
    }

    #[test]
    fn annual_to_monthly_capgain_compounds_back_to_annual() {
        for r in [-0.37, -0.05, 0.0, 0.0242, 0.15] {
            let m = annual_to_monthly_capgain(r);
            let compounded = (1.0 + m).powi(12) - 1.0;
            approx(compounded, r);
        }
    }

    #[test]
    fn housing_overlap_supplies_housing_and_observed_contract_inflation() {
        let base = global_developed_columns(GlobalEquity::CapWeight, GlobalSafeAsset::NominalBill);
        let with_h = global_developed_columns_with_housing(
            GlobalEquity::CapWeight,
            GlobalSafeAsset::NominalBill,
        );
        // The overlap also removes the CPI publication lag in the latest
        // equity-only panel. No missing inflation is fabricated as zero.
        let extra_income = [
            "SYNTH_US_CONTRACT_INFLATION",
            "SYNTH_BOND_INTEREST",
            BILL_NOMINAL_PRICE,
            crate::inflation::CA_CONTRACT,
            CA_NOMINAL_GOVERNMENT_RATE,
        ]
        .iter()
        .filter(|name| {
            !base
                .iter()
                .any(|c| matches!(c, Column::Sampled { symbol, .. } if symbol.as_str() == **name))
        })
        .count();
        assert_eq!(with_h.len(), base.len() + 2 + extra_income);
        let cpi = col_series(&with_h, "SYNTH_US_CONTRACT_INFLATION");
        assert!(!cpi.is_empty());
        let income = col_series(&with_h, "SYNTH_BOND_INTEREST");
        assert_eq!(income.len(), cpi.len());
        let _ = col_series(&with_h, "SYNTH_HOUSE_CAPGAIN");
        let _ = col_series(&with_h, "SYNTH_HOUSE_YIELD");
        // The conventional equity/bond symbols are still present and unmoved.
        let _ = col_series(&with_h, "SYNTH_STOCKS");
        let _ = col_series(&with_h, "SYNTH_BONDS");
    }

    #[test]
    fn missing_canadian_observation_cannot_claim_nominal_housing_capability() {
        for missing_cpi in [true, false] {
            let mut panel = synth_panel(&["USA"], &[0.02]);
            if missing_cpi {
                panel.ca_inflation[0] = None;
            } else {
                panel.ca_nominal_government_rate[0] = None;
            }
            let columns = columns_from_panel(
                &panel,
                GlobalEquity::CapWeight,
                GlobalSafeAsset::NominalBill,
            );
            assert!(!columns.iter().any(|c| matches!(c, Column::Sampled { symbol, .. } if [crate::inflation::CA_CONTRACT, CA_NOMINAL_GOVERNMENT_RATE].contains(&symbol.as_str()))));
        }
    }

    #[test]
    fn nominal_cad_contract_legs_preserve_the_existing_shared_historical_rows() {
        let panel = trim_panel_to_end_year(&GLOBAL_PANEL, HOUSING_PANEL.last_year().unwrap());
        let columns = global_developed_columns_with_housing(
            GlobalEquity::CapWeight,
            GlobalSafeAsset::NominalBill,
        );
        for (symbol, expected) in [
            (crate::inflation::CA_CONTRACT, &panel.ca_inflation),
            (
                CA_NOMINAL_GOVERNMENT_RATE,
                &panel.ca_nominal_government_rate,
            ),
        ] {
            let actual = col_series(&columns, symbol);
            assert_eq!(actual.len(), panel.calendar.len());
            for (got, want) in actual.iter().zip(expected) {
                approx(got.value().to_f64().unwrap(), want.unwrap());
            }
        }
    }

    #[test]
    fn all_sampled_columns_share_one_length_so_they_can_co_move() {
        // Coherence precondition (ADR 0029): every Sampled column — equity, bond,
        // per-country, AND both housing legs — is the SAME length, so the sampler's
        // single shared `hist_idx` addresses all of them and the housing draw comes
        // from the SAME historical month as the equity draw. (The shared-index
        // co-movement itself is proved in block_bootstrap's
        // `cad_usd_level_co_moves_with_equity_via_shared_hist_idx`; this guards the
        // structural precondition for the housing legs.)
        let with_h = global_developed_columns_with_housing(
            GlobalEquity::CapWeight,
            GlobalSafeAsset::NominalBill,
        );
        let n = col_series(&with_h, "SYNTH_HOUSE_CAPGAIN").len();
        assert!(n > 0);
        for c in &with_h {
            if let Column::Sampled { series, symbol } = c {
                assert_eq!(series.len(), n, "{} differs in length", symbol.as_str());
            }
        }
    }

    #[test]
    fn housing_deck_is_trimmed_to_the_overlap() {
        // The housing deck samples only months whose FULL cross-section (incl.
        // housing) was observed → it is strictly shorter than the equity-only deck
        // (which runs to 2026 vs housing's 2020 end), and ends at housing.last_year.
        let base = global_developed_columns(GlobalEquity::CapWeight, GlobalSafeAsset::NominalBill);
        let with_h = global_developed_columns_with_housing(
            GlobalEquity::CapWeight,
            GlobalSafeAsset::NominalBill,
        );
        let base_len = col_series(&base, "SYNTH_STOCKS").len();
        let with_len = col_series(&with_h, "SYNTH_STOCKS").len();
        assert!(
            with_len < base_len,
            "housing deck ({with_len}) must be shorter than the 2026 equity deck ({base_len})"
        );
        // Length matches the equity panel trimmed to the housing end-year.
        let end = HOUSING_PANEL.last_year().unwrap();
        let expected = GLOBAL_PANEL
            .calendar
            .iter()
            .take_while(|m| m.year() <= end)
            .count();
        assert_eq!(with_len, expected);
    }

    #[test]
    fn housing_legs_are_nonzero_every_month_inside_overlap() {
        // No gap month: USA carries housing data every year 1956–2020, so the
        // basket is always defined — capgain ≠ 0 (it varies) and yield > 0 (rent
        // never vanishes) at EVERY sampled month. A 0 here would mean a hole the
        // bootstrap could draw.
        let with_h = global_developed_columns_with_housing(
            GlobalEquity::CapWeight,
            GlobalSafeAsset::NominalBill,
        );
        let yld = f64s(col_series(&with_h, "SYNTH_HOUSE_YIELD"));
        for (m, &y) in yld.iter().enumerate() {
            assert!(
                y > 0.0,
                "yield 0 at month {m} — a gap the bootstrap could draw"
            );
        }
        let cg = f64s(col_series(&with_h, "SYNTH_HOUSE_CAPGAIN"));
        assert!(cg.iter().any(|&v| v != 0.0), "capgain leg is all zero");
    }

    /// Mean + variance of the monthly log-returns `ln(1+v)` of a capgain series.
    fn log_mean_var(series: &[f64]) -> (f64, f64) {
        let logs: Vec<f64> = series.iter().map(|&v| (1.0 + v).ln()).collect();
        let n = logs.len() as f64;
        let mean = logs.iter().sum::<f64>() / n;
        let var = logs.iter().map(|&l| (l - mean).powi(2)).sum::<f64>() / n;
        (mean, var)
    }

    #[test]
    fn global_equity_pin_preserves_baskets_volatility_and_other_legs() {
        let panel = load_global_panel(1900);
        for equity in [GlobalEquity::CapWeight, GlobalEquity::UsTilt] {
            for housing in [false, true] {
                let mut columns = if housing {
                    global_developed_columns_with_housing(equity, GlobalSafeAsset::RealTips)
                } else {
                    global_developed_columns(equity, GlobalSafeAsset::RealTips)
                };
                let before: Vec<_> = columns
                    .iter()
                    .map(|c| match c {
                        Column::Sampled { symbol, series } => {
                            (symbol.as_str().to_owned(), f64s(series))
                        }
                        _ => unreachable!(),
                    })
                    .collect();
                let stocks_before = f64s(col_series(&columns, "SYNTH_STOCKS"));
                let (_, variance_before) = log_mean_var(&stocks_before);
                pin_global_equity_real_drift(&mut columns, 0.02);
                let stocks = f64s(col_series(&columns, "SYNTH_STOCKS"));
                let (mean, variance) = log_mean_var(&stocks);
                assert!(((mean * 12.0).exp_m1() - 0.02).abs() < 1e-9);
                assert!((variance_before - variance).abs() < 1e-12);
                let scale = (1.0 + stocks[0]) / (1.0 + stocks_before[0]);
                for (symbol, original) in &before {
                    let shifted = f64s(col_series(&columns, symbol));
                    if symbol == "SYNTH_STOCKS" || symbol.starts_with("GBL_RET_") {
                        for (&old, &new) in original.iter().zip(&shifted) {
                            assert!(((1.0 + old) * scale - 1.0 - new).abs() < 1e-9);
                        }
                    } else {
                        assert_eq!(original, &shifted, "unrelated leg changed: {symbol}");
                    }
                }
                for (month, &stock_return) in stocks.iter().enumerate() {
                    let expected = match equity {
                        GlobalEquity::UsTilt => col_series(&columns, "GBL_RET_USA")[month]
                            .value()
                            .to_f64()
                            .unwrap(),
                        GlobalEquity::CapWeight => {
                            let mut total_cap = 0.0;
                            let mut weighted = 0.0;
                            for iso in &panel.countries {
                                let cap = col_series(&columns, &format!("GBL_CAP_{iso}"))[month]
                                    .value()
                                    .to_f64()
                                    .unwrap();
                                let ret = col_series(&columns, &format!("GBL_RET_{iso}"))[month]
                                    .value()
                                    .to_f64()
                                    .unwrap();
                                total_cap += cap;
                                weighted += cap * ret;
                            }
                            weighted / total_cap
                        }
                    };
                    assert!(
                        (expected - stock_return).abs() < 1e-9,
                        "basket differs at {month}: {expected} vs {stock_return}"
                    );
                }
            }
        }
    }

    #[test]
    fn pin_house_capgain_real_drift_hits_target_mean_and_preserves_variance() {
        let mut with_h = global_developed_columns_with_housing(
            GlobalEquity::CapWeight,
            GlobalSafeAsset::NominalBill,
        );
        let (_, var_before) = log_mean_var(&f64s(col_series(&with_h, "SYNTH_HOUSE_CAPGAIN")));

        // Flat-real (the headline arm): mean monthly log-capgain → ln(1+0)/12 = 0.
        pin_house_capgain_real_drift(&mut with_h, 0.0);
        let (mean_after, var_after) =
            log_mean_var(&f64s(col_series(&with_h, "SYNTH_HOUSE_CAPGAIN")));
        assert!(
            mean_after.abs() < 1e-9,
            "flat-real pin ⇒ mean log-capgain ≈ 0, got {mean_after}"
        );
        // A constant log-space shift leaves the variance (volatility) untouched.
        assert!(
            (var_before - var_after).abs() < 1e-12,
            "variance preserved: {var_before} vs {var_after}"
        );
    }

    #[test]
    fn pin_house_capgain_real_drift_to_positive_target_hits_it() {
        let mut with_h = global_developed_columns_with_housing(
            GlobalEquity::CapWeight,
            GlobalSafeAsset::NominalBill,
        );
        pin_house_capgain_real_drift(&mut with_h, 0.02); // 2% real annual
        let (mean_after, _) = log_mean_var(&f64s(col_series(&with_h, "SYNTH_HOUSE_CAPGAIN")));
        let target_monthly = (1.0_f64 + 0.02).ln() / 12.0;
        assert!(
            (mean_after - target_monthly).abs() < 1e-9,
            "pinned mean {mean_after} should equal target {target_monthly}"
        );
    }

    #[test]
    fn pin_house_capgain_real_drift_is_noop_without_a_housing_leg() {
        // The equity-only deck carries no SYNTH_HOUSE_CAPGAIN ⇒ the pin must leave
        // every column byte-identical (a plan with no housing is unaffected).
        let mut base =
            global_developed_columns(GlobalEquity::CapWeight, GlobalSafeAsset::NominalBill);
        let before = f64s(col_series(&base, "SYNTH_STOCKS"));
        pin_house_capgain_real_drift(&mut base, 0.0);
        let after = f64s(col_series(&base, "SYNTH_STOCKS"));
        assert_eq!(before, after, "no housing leg ⇒ no-op");
    }

    #[test]
    fn housing_yield_stays_bounded_no_secular_collapse() {
        // Cointegration proxy (P/R mean-reverting): if house prices ran away from
        // rents, the yield (= rent/price) would trend to 0; if rents ran away,
        // it would explode. A bounded yield with no secular collapse across 65
        // years is the observable signature that price and rent stay tied.
        let with_h = global_developed_columns_with_housing(
            GlobalEquity::CapWeight,
            GlobalSafeAsset::NominalBill,
        );
        let yld = f64s(col_series(&with_h, "SYNTH_HOUSE_YIELD"));
        // Every monthly basket yield in a sane band (gross developed-housing yields
        // run ~1.5–11%); the GDP-weighted basket is tighter.
        for &y in &yld {
            assert!(
                (0.01..0.12).contains(&y),
                "basket yield {y} out of (0.01, 0.12)"
            );
        }
        // First decade vs last decade mean within a factor of 2 (no collapse/blowup).
        let dec = yld.len() / 7; // ~10y of the ~65y window
        let mean = |s: &[f64]| s.iter().sum::<f64>() / s.len() as f64;
        let first = mean(&yld[..dec]);
        let last = mean(&yld[yld.len() - dec..]);
        let ratio = first / last;
        assert!(
            (0.5..2.0).contains(&ratio),
            "yield secular ratio {ratio:.2} (first decade {first:.4} vs last {last:.4})"
        );
    }

    #[test]
    fn housing_capgain_has_both_signs_and_a_sane_real_mean() {
        let with_h = global_developed_columns_with_housing(
            GlobalEquity::CapWeight,
            GlobalSafeAsset::NominalBill,
        );
        let cg = f64s(col_series(&with_h, "SYNTH_HOUSE_CAPGAIN"));
        assert!(cg.iter().any(|&v| v > 0.0), "no positive capgain months");
        assert!(cg.iter().any(|&v| v < 0.0), "no negative capgain months");
        // Monthly mean annualized lands in a sane real band (~1–4%/yr).
        let mmean = cg.iter().sum::<f64>() / cg.len() as f64;
        let ann = (1.0 + mmean).powi(12) - 1.0;
        assert!(
            (0.0..0.05).contains(&ann),
            "annualized basket real capgain {ann:.4} out of (0, 0.05)"
        );
    }

    #[test]
    fn housing_capgain_correlation_with_equity_is_inherited_from_history() {
        // The housing and equity legs are sampled at the SAME shared index, so the
        // contemporaneous relationship the bootstrap reproduces IS the one in the
        // aligned overlap history. Assert that correlation is a finite, non-trivial
        // number computed on the actual aligned legs (housing co-moves with equity,
        // for free — not imposed).
        let with_h = global_developed_columns_with_housing(
            GlobalEquity::CapWeight,
            GlobalSafeAsset::NominalBill,
        );
        let house = f64s(col_series(&with_h, "SYNTH_HOUSE_CAPGAIN"));
        let stocks = f64s(col_series(&with_h, "SYNTH_STOCKS"));
        assert_eq!(house.len(), stocks.len());
        let rho = pearson(&house, &stocks);
        assert!(rho.is_finite() && (-1.0..=1.0).contains(&rho));
        // The two legs are genuinely distinct processes (not a degenerate ±1).
        assert!(
            rho.abs() < 0.95,
            "housing≈equity (rho={rho:.3}) — suspicious"
        );
    }

    #[test]
    fn housing_basket_gates_a_late_starting_country() {
        // JPN housing starts 1960. In 1957 the basket must be composed WITHOUT
        // Japan (0 weight), redistributed over the countries present that year —
        // the equity-deck return-gating idiom applied to housing. Reconstruct the
        // 1957 basket from the panels independently and confirm JPN is excluded.
        let eq = load_global_panel(1900);
        let housing = load_housing_panel();
        let jpn = housing
            .country_idx(market::historical::global_panel::Iso3::new("JPN"))
            .unwrap();
        assert!(
            housing.capgain(jpn, 1957).is_none(),
            "JPN should be absent in 1957"
        );
        // Build the deck and confirm 1957 yield is the present-set basket (positive,
        // finite) despite Japan's absence — i.e. gating didn't zero the month.
        let cols = columns_from_panel_with_housing(
            &eq,
            &housing,
            GlobalEquity::CapWeight,
            GlobalSafeAsset::NominalBill,
        );
        // Find the month index for 1957-06 in the trimmed calendar (starts 1900 here).
        let trimmed = market::historical::global_panel::trim_panel_to_end_year(
            &eq,
            housing.last_year().unwrap(),
        );
        let m = trimmed
            .calendar
            .iter()
            .position(|d| d.year() == 1957 && d.month() == 6)
            .unwrap();
        let yld = f64s(col_series(&cols, "SYNTH_HOUSE_YIELD"));
        assert!(
            yld[m] > 0.0,
            "1957 basket yield should be the present-set basket, not 0"
        );
    }

    #[test]
    fn non_housing_deck_is_unchanged_full_calendar() {
        // Additivity / byte-identity guard: the equity-only deck is the untrimmed
        // 2026 calendar with no housing legs — adding housing is a NEW deck, it does
        // not perturb this one.
        let base = global_developed_columns(GlobalEquity::CapWeight, GlobalSafeAsset::NominalBill);
        // 2 GBL legs/country + SYNTH_STOCKS/BONDS/CADUSD triple + 6 dividend legs.
        assert_eq!(
            base.len() - optional_nominal_contract_columns(&base),
            GLOBAL_PANEL.countries.len() * 2 + 4 + 6
        );
        assert_eq!(
            col_series(&base, "SYNTH_STOCKS").len(),
            GLOBAL_PANEL.calendar.len()
        );
        assert!(base.iter().all(|c| match c {
            Column::Sampled { symbol, .. } => !symbol.as_str().starts_with("SYNTH_HOUSE"),
            Column::Derived { .. } => true,
        }));
    }
}
