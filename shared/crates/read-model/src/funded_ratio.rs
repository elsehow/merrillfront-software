//! Deterministic funded-ratio SCREEN (ADR 0125) — a balance-sheet
//! feasibility check ahead of the MC essentials gate.
//!
//! ```text
//! FR = (wealth + PV(income net of settled tax))
//!      ─────────────────────────────────────────
//!      (PV(essential outflows) + PV(net purchase outlays))
//! ```
//!
//! discounted on a flat safe real curve (the TIPS leg's deterministic
//! stand-in), CAD flows at the pinned tax FX. Conservative relative to the
//! gate — no equity credit, no house-appreciation credit, no tol slack — so
//! it is a SCREEN, never a verdict: `Dead` / `Safe` skip the MC essentials
//! gate only when the ratio clears the calibrated band; `Near` cells still
//! run the confirming 2000-path cells. Band calibration + known biases
//! (registered wealth counted pre-withdrawal-tax, deterministic lifespan)
//! are recorded in ADR 0125.
//!
//! Income tax is GROUND-UP, not a rate heuristic: each income year is
//! settled through the real dual-filer engine
//! ([`estimated_annual_tax_usd`](crate::cash_runway::estimated_annual_tax_usd)),
//! so a retirement-year sweep sees the true marginal-rate response.
//!
//! Buy worlds mirror the sim's ADR 0123 identity: the universal-rent debit
//! stays in the essential schedule for the whole horizon and the purchase
//! contributes its imputed-rent dividend as an offset, alongside the down
//! payment + transaction lump, the mortgage-payment stream (all-in real
//! coupon, deck-calibrated default), carrying costs, and — for a phase sold
//! at the downsize — the sale recovery (price at t0 real level minus the
//! outstanding balance, net of selling costs; never appreciation).

use serde::Serialize;

use cashflow::event::CashflowEvent;
use cashflow::schedule::{CashflowSchedule, Direction};
use cashflow::{CategoryFacet, CurrencyFacet, YearMonth};
use domain::time::Date;
use events::EventLog;
use rust_decimal::prelude::ToPrimitive;
use sim::horizon::horizon_from_log;
use std::collections::BTreeMap;

/// Screening constants. Defaults are deck-calibrated modeling constants
/// (not preference dials): the discount rate is the historical safe real
/// mean (v1.3.0 sanity study), the mortgage coupon is the CA-rate leg's
/// all-in real level (ADR 0119 calibration), and the verdict band is set
/// against the 2026-07 2000-path boundary cells (ADR 0125).
#[derive(Debug, Clone)]
pub struct FundedRatioParams {
    /// Flat safe real discount rate (annual). Default 2.19% — the historical
    /// safe real mean the `funding_ratio` example anchored on.
    pub discount_rate_annual: f64,
    /// All-in real mortgage coupon (annual), spread included. Default 4.5%
    /// — the calibrated `SYNTH_CA_RATE` mortgage level (87aecab5).
    pub mortgage_rate_annual: f64,
    /// The `--housing_buy_rung` scenario selector (rent base case when None).
    pub buy_rung: Option<u8>,
    /// `FR <= dead_below` ⇒ `Dead`; `FR >= safe_above` ⇒ `Safe`.
    pub dead_below: f64,
    pub safe_above: f64,
}

impl Default for FundedRatioParams {
    fn default() -> Self {
        Self {
            discount_rate_annual: 0.0219,
            mortgage_rate_annual: 0.045,
            buy_rung: None,
            dead_below: DEFAULT_DEAD_BELOW,
            safe_above: DEFAULT_SAFE_ABOVE,
        }
    }
}

/// Legacy screening defaults, not a universal safety certificate. Revalidate
/// these heuristic thresholds for the selected objective, tolerance, market
/// deck and household inputs before using them to skip confirming simulations.
pub const DEFAULT_DEAD_BELOW: f64 = 1.0;
pub const DEFAULT_SAFE_ABOVE: f64 = 3.5;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ScreenVerdict {
    /// Clearly under-funded at safe-rate discounting: skip the MC gate,
    /// the cell cannot pass.
    Dead,
    /// Inside the calibrated band: run the confirming MC cells.
    Near,
    /// Clearly over-funded even with no equity credit: skip the MC gate,
    /// the floor holds.
    Safe,
}

/// One engaged purchase's deterministic PV legs (all real USD, pinned FX).
/// Positive legs are outlays; `dividend_offset_pv_usd` and
/// `sale_credit_pv_usd` are recoveries subtracted in `net_pv_usd`.
#[derive(Debug, Clone, Serialize)]
pub struct PurchaseOutlayView {
    pub phase: String,
    pub rung: u8,
    /// Months from the evaluation date to the purchase (window start — the
    /// mortgage origination anchor, matching the sim's rare-tail dating).
    pub buy_month_offset: u32,
    pub sale_month_offset: Option<u32>,
    /// Down payment + purchase transaction cost, discounted to t0.
    pub lump_pv_usd: f64,
    /// Mortgage payments (all-in real coupon), discounted.
    pub mortgage_pv_usd: f64,
    pub carrying_pv_usd: f64,
    /// The ADR 0123 imputed-rent dividend over the hold — it nets the
    /// universal-rent debit that stays in the essential schedule.
    pub dividend_offset_pv_usd: f64,
    /// Downsize-sale recovery: t0-real price net of selling costs, minus the
    /// outstanding mortgage balance, discounted. 0 for held-to-horizon.
    pub sale_credit_pv_usd: f64,
    pub net_pv_usd: f64,
}

/// The screen's full component breakdown — exposed so a study log records
/// WHY a cell screened `Dead`/`Safe`, not just that it did.
#[derive(Debug, Clone, Serialize)]
pub struct FundedRatioView {
    pub horizon_months: u32,
    pub discount_rate_annual: f64,
    pub mortgage_rate_annual: f64,
    pub buy_rung: Option<u8>,
    pub wealth_usd: f64,
    /// PV of income flows, each year scaled by its ground-up settled tax.
    pub pv_income_usd: f64,
    /// PV of `Out`/`Essential` schedule flows (universal-rent debit included).
    pub pv_essentials_usd: f64,
    /// Net PV of every engaged purchase (0 in the rent base case).
    pub pv_purchase_usd: f64,
    pub purchases: Vec<PurchaseOutlayView>,
    pub ratio: f64,
    pub dead_below: f64,
    pub safe_above: f64,
    pub verdict: ScreenVerdict,
}

/// The decoded parameters of one auto-engaged catalogue purchase — the
/// screen-side mirror of the strategy builder's `HomePurchase` (kept local so
/// the read-model does not grow a `strategy` dependency; the fields come off
/// the same `HousingPurchaseConfigured` event).
#[derive(Debug, Clone)]
struct EngagedPurchase {
    phase: String,
    rung: u8,
    buy_month_offset: u32,
    sale_month_offset: Option<u32>,
    selling_cost_fraction: f64,
    price_cad: f64,
    imputed_rent_monthly_cad: f64,
    carrying_cost_monthly_cad: f64,
    down_payment_fraction: f64,
    amortization_months: u32,
    transaction_cost_fraction: f64,
}

/// Pinned CAD→USD (the tax/test seam, 0.73) — the task-blessed screen FX.
fn pinned_fx() -> f64 {
    tax::fx::pinned_cad_usd().rate().to_f64().unwrap_or(0.73)
}

fn disc(rate_annual: f64, months: u32) -> f64 {
    (1.0 + rate_annual).powf(-(months as f64) / 12.0)
}

fn month_offset(t0: YearMonth, ym: YearMonth) -> i32 {
    (ym.year() - t0.year()) * 12 + (ym.month() as i32 - t0.month() as i32)
}

/// Level monthly payment amortizing `principal` over `n` months at annual
/// rate `rate_annual` (effective-monthly conversion — the screen's
/// deterministic stand-in for the sim's Canadian semi-annual re-strikes).
fn amortized_payment(principal: f64, rate_annual: f64, n: u32) -> f64 {
    if principal <= 0.0 || n == 0 {
        return 0.0;
    }
    let i = (1.0 + rate_annual).powf(1.0 / 12.0) - 1.0;
    if i <= 0.0 {
        return principal / n as f64;
    }
    principal * i / (1.0 - (1.0 + i).powi(-(n as i32)))
}

/// Outstanding balance after `k` of `n` payments (standard amortization
/// identity; `balance(n) == 0`).
fn amortized_balance(principal: f64, rate_annual: f64, n: u32, k: u32) -> f64 {
    if principal <= 0.0 || k >= n {
        return 0.0;
    }
    let i = (1.0 + rate_annual).powf(1.0 / 12.0) - 1.0;
    if i <= 0.0 {
        return principal * (1.0 - k as f64 / n as f64);
    }
    let growth_n = (1.0 + i).powi(n as i32);
    let growth_k = (1.0 + i).powi(k as i32);
    principal * (growth_n - growth_k) / (growth_n - 1.0)
}

/// Flow magnitude in USD at the screen FX.
fn flow_usd(flow: &cashflow::schedule::RealizedCashflow, fx: f64) -> f64 {
    let native = flow.amount.amount().to_f64().unwrap_or(0.0);
    match flow.facets.currency {
        CurrencyFacet::Cad => native * fx,
        _ => native,
    }
}

/// PV of `Out`/`Essential` flows strictly after `t0`, and per-year GROSS
/// `In`/`Income` sums (undiscounted, for the tax settlement) alongside their
/// discounted PVs. Savings reclassifications (`FutureSavings`) move money
/// between pockets and are excluded from both sides; `Discretionary` flows
/// throttle to zero before the floor breaches and are excluded too.
struct SchedulePvs {
    pv_essentials: f64,
    /// year → (gross income that year, PV of that year's income flows).
    income_by_year: BTreeMap<i32, (f64, f64)>,
}

fn schedule_pvs(schedule: &CashflowSchedule, t0: YearMonth, rate: f64, fx: f64) -> SchedulePvs {
    let mut pv_essentials = 0.0;
    let mut income_by_year: BTreeMap<i32, (f64, f64)> = BTreeMap::new();
    for (ym, flows) in schedule.by_month.iter() {
        let m = month_offset(t0, *ym);
        if m <= 0 {
            continue;
        }
        let d = disc(rate, m as u32);
        for flow in flows {
            let usd = flow_usd(flow, fx);
            match (flow.direction, flow.facets.category) {
                (Direction::Out, CategoryFacet::Essential) => pv_essentials += usd * d,
                (Direction::In, CategoryFacet::Income) => {
                    let entry = income_by_year.entry(ym.year()).or_insert((0.0, 0.0));
                    entry.0 += usd;
                    entry.1 += usd * d;
                }
                _ => {}
            }
        }
    }
    SchedulePvs {
        pv_essentials,
        income_by_year,
    }
}

/// PV of income with each year's flows scaled by `1 − tax/gross` (floored at
/// 0) from the caller-supplied settled-tax map. Kept separate from the tax
/// engine so the scaling math is testable on synthetic inputs (ADR 0078).
fn pv_income_net(
    income_by_year: &BTreeMap<i32, (f64, f64)>,
    tax_by_year: &BTreeMap<i32, f64>,
) -> f64 {
    income_by_year
        .iter()
        .map(|(year, (gross, pv))| {
            if *gross <= 0.0 {
                return 0.0;
            }
            let tax = tax_by_year.get(year).copied().unwrap_or(0.0);
            let net_fraction = (1.0 - tax / gross).max(0.0);
            pv * net_fraction
        })
        .sum()
}

/// Decode + clamp the auto-engaging catalogue purchases for `rung` — the
/// screen-side mirror of the strategy builder's two-pass clamp (each phase
/// engages `min(rung, its top windowed rung)`; fixed-timing and windowless
/// entries never auto-engage).
fn engaged_purchases(log: &EventLog, rung: u8) -> Vec<EngagedPurchase> {
    let mut top_by_phase: BTreeMap<String, u8> = BTreeMap::new();
    let mut decoded = Vec::new();
    for env in log.iter() {
        if env.variant != "CashflowEvent::HousingPurchaseConfigured" {
            continue;
        }
        let Ok(CashflowEvent::HousingPurchaseConfigured {
            phase,
            rung: entry_rung,
            purchase_month_offset,
            sale_month_offset,
            selling_cost_fraction,
            price,
            imputed_rent_monthly,
            carrying_cost_monthly,
            down_payment_fraction,
            amortization_months,
            transaction_cost_fraction,
            flex_buy_window,
            ..
        }) = cashflow::codec::decode(env)
        else {
            continue;
        };
        let Some((start_offset, _end_offset)) = flex_buy_window else {
            continue;
        };
        let top = top_by_phase.entry(phase.as_str().to_string()).or_insert(0);
        *top = (*top).max(entry_rung);
        decoded.push(EngagedPurchase {
            phase: phase.as_str().to_string(),
            rung: entry_rung,
            // Window start = `purchase_month_offset` by construction; keep the
            // window's own start as the origination anchor.
            buy_month_offset: start_offset.max(purchase_month_offset),
            sale_month_offset,
            selling_cost_fraction,
            price_cad: price.to_f64_lossy(),
            imputed_rent_monthly_cad: imputed_rent_monthly.to_f64_lossy(),
            carrying_cost_monthly_cad: carrying_cost_monthly.to_f64_lossy(),
            down_payment_fraction,
            amortization_months,
            transaction_cost_fraction,
        });
    }
    decoded
        .into_iter()
        .filter(|p| {
            let top = top_by_phase.get(&p.phase).copied().unwrap_or(0);
            p.rung == rung.min(top)
        })
        .collect()
}

/// The deterministic PV legs of one engaged purchase.
fn purchase_outlay(
    p: &EngagedPurchase,
    rate: f64,
    mortgage_rate: f64,
    horizon_months: u32,
    fx: f64,
) -> PurchaseOutlayView {
    let t_star = p.buy_month_offset.min(horizon_months);
    let end_m = p
        .sale_month_offset
        .unwrap_or(horizon_months)
        .min(horizon_months);

    let price_usd = p.price_cad * fx;
    let down_usd = price_usd * p.down_payment_fraction.clamp(0.0, 1.0);
    let principal_usd = (price_usd - down_usd).max(0.0);
    let txn_usd = price_usd * p.transaction_cost_fraction.max(0.0);
    let lump_pv = (down_usd + txn_usd) * disc(rate, t_star);

    let n = p.amortization_months;
    let payment = amortized_payment(principal_usd, mortgage_rate, n);
    let carrying_usd = p.carrying_cost_monthly_cad * fx;
    let dividend_usd = p.imputed_rent_monthly_cad * fx;

    let mut mortgage_pv = 0.0;
    let mut carrying_pv = 0.0;
    let mut dividend_pv = 0.0;
    for m in (t_star + 1)..=end_m {
        let d = disc(rate, m);
        if m <= t_star + n {
            mortgage_pv += payment * d;
        }
        carrying_pv += carrying_usd * d;
        dividend_pv += dividend_usd * d;
    }

    let sale_credit_pv = match p.sale_month_offset {
        Some(s) if s <= horizon_months && s > t_star => {
            let bal = amortized_balance(principal_usd, mortgage_rate, n, s - t_star);
            (price_usd * (1.0 - p.selling_cost_fraction.max(0.0)) - bal) * disc(rate, s)
        }
        _ => 0.0,
    };

    let net = lump_pv + mortgage_pv + carrying_pv - dividend_pv - sale_credit_pv;
    PurchaseOutlayView {
        phase: p.phase.clone(),
        rung: p.rung,
        buy_month_offset: t_star,
        sale_month_offset: p.sale_month_offset,
        lump_pv_usd: lump_pv,
        mortgage_pv_usd: mortgage_pv,
        carrying_pv_usd: carrying_pv,
        dividend_offset_pv_usd: dividend_pv,
        sale_credit_pv_usd: sale_credit_pv,
        net_pv_usd: net,
    }
}

fn verdict(ratio: f64, dead_below: f64, safe_above: f64) -> ScreenVerdict {
    if ratio <= dead_below {
        ScreenVerdict::Dead
    } else if ratio >= safe_above {
        ScreenVerdict::Safe
    } else {
        ScreenVerdict::Near
    }
}

/// Compose the pure pieces into the view. `tax_by_year` is injected so the
/// composition is testable on synthetic inputs; the CLI entry point
/// ([`build_funded_ratio`]) settles it ground-up.
fn build_with_taxes(
    log: &EventLog,
    wealth_usd: f64,
    params: &FundedRatioParams,
    tax_by_year: &BTreeMap<i32, f64>,
) -> FundedRatioView {
    let horizon = horizon_from_log(log);
    let horizon_months = horizon.len_months;
    let t0_date = horizon.start_at.date();
    let t0 = YearMonth::from_date(t0_date);
    let total = t0.month() as i32 - 1 + horizon_months as i32;
    let horizon_end = Date::from_ymd(t0.year() + total / 12, (total % 12) as u32 + 1, 1)
        .expect("horizon end within Date range");

    let schedule = cashflow::schedule_from_log(log, horizon_end);
    let fx = pinned_fx();
    let rate = params.discount_rate_annual;

    let pvs = schedule_pvs(&schedule, t0, rate, fx);
    let pv_income = pv_income_net(&pvs.income_by_year, tax_by_year);

    let purchases: Vec<PurchaseOutlayView> = match params.buy_rung {
        Some(rung) => engaged_purchases(log, rung)
            .iter()
            .map(|p| purchase_outlay(p, rate, params.mortgage_rate_annual, horizon_months, fx))
            .collect(),
        None => Vec::new(),
    };
    let pv_purchase: f64 = purchases.iter().map(|p| p.net_pv_usd).sum();

    let denominator = pvs.pv_essentials + pv_purchase;
    let numerator = wealth_usd + pv_income;
    let ratio = if denominator <= 0.0 {
        f64::INFINITY
    } else {
        numerator / denominator
    };

    FundedRatioView {
        horizon_months,
        discount_rate_annual: rate,
        mortgage_rate_annual: params.mortgage_rate_annual,
        buy_rung: params.buy_rung,
        wealth_usd,
        pv_income_usd: pv_income,
        pv_essentials_usd: pvs.pv_essentials,
        pv_purchase_usd: pv_purchase,
        purchases,
        ratio,
        dead_below: params.dead_below,
        safe_above: params.safe_above,
        verdict: verdict(ratio, params.dead_below, params.safe_above),
    }
}

/// Build the funded-ratio screen off a compiled plan log. Income tax is
/// settled ground-up per income year through the dual-filer engine (planned
/// ordinary income only — realized capital gains are path-dependent and get
/// no credit here, consistent with the screen's no-equity-credit stance). A
/// year's tax the engine refuses is refused here too.
pub fn build_funded_ratio(
    log: &EventLog,
    wealth_usd: f64,
    params: &FundedRatioParams,
) -> Result<FundedRatioView, tax_optimize::settle::SettleError> {
    let horizon = horizon_from_log(log);
    let t0_date = horizon.start_at.date();
    let t0 = YearMonth::from_date(t0_date);
    let total = t0.month() as i32 - 1 + horizon.len_months as i32;
    let horizon_end = Date::from_ymd(t0.year() + total / 12, (total % 12) as u32 + 1, 1)
        .expect("horizon end within Date range");

    // Which years carry income? Settle exactly those.
    let schedule = cashflow::schedule_from_log(log, horizon_end);
    let fx = pinned_fx();
    let income_years: Vec<i32> = schedule_pvs(&schedule, t0, params.discount_rate_annual, fx)
        .income_by_year
        .keys()
        .copied()
        .collect();
    let tax_by_year: BTreeMap<i32, f64> = income_years
        .into_iter()
        .map(|y| {
            crate::cash_runway::estimated_annual_tax_usd(log, y, horizon_end).map(|tax| (y, tax))
        })
        .collect::<Result<_, _>>()?;
    Ok(build_with_taxes(log, wealth_usd, params, &tax_by_year))
}

#[cfg(test)]
mod tests {
    use super::*;
    use cashflow::facet::{FacetBag, PathDependenceFacet, SocialInsuranceFacet, TaxFacet};
    use cashflow::schedule::RealizedCashflow;
    use domain::currency::{Currency, USD};
    use domain::id::{EventId, MemberId};
    use rust_decimal::Decimal;

    fn flow(
        amount: i64,
        direction: Direction,
        category: CategoryFacet,
        currency: CurrencyFacet,
    ) -> RealizedCashflow {
        RealizedCashflow {
            source_event: EventId::new(),
            member: MemberId::new(),
            direction,
            amount: Currency::<USD>::new(Decimal::from(amount)),
            facets: FacetBag {
                category,
                path_dependence: PathDependenceFacet::Independent,
                tax: TaxFacet::TaxFree,
                social_insurance: SocialInsuranceFacet::None,
                currency,
            },
            condition: cashflow::Condition::Always,
        }
    }

    fn ym(y: i32, m: u32) -> YearMonth {
        YearMonth::new(y, m).unwrap()
    }

    // ---- schedule PVs ----

    #[test]
    fn essential_out_flows_discount_at_the_curve() {
        let mut s = CashflowSchedule::new();
        // $1200 essential 12 months out at 0% rate ⇒ PV = $1200.
        s.append(
            ym(2031, 1),
            flow(
                1200,
                Direction::Out,
                CategoryFacet::Essential,
                CurrencyFacet::Usd,
            ),
        );
        let pvs = schedule_pvs(&s, ym(2030, 1), 0.0, 0.73);
        assert!((pvs.pv_essentials - 1200.0).abs() < 1e-9);
        // At 5%: 1200 / 1.05.
        let pvs = schedule_pvs(&s, ym(2030, 1), 0.05, 0.73);
        assert!((pvs.pv_essentials - 1200.0 / 1.05).abs() < 1e-6);
    }

    #[test]
    fn cad_flows_convert_at_the_screen_fx() {
        let mut s = CashflowSchedule::new();
        s.append(
            ym(2031, 1),
            flow(
                1000,
                Direction::Out,
                CategoryFacet::Essential,
                CurrencyFacet::Cad,
            ),
        );
        let pvs = schedule_pvs(&s, ym(2030, 1), 0.0, 0.73);
        assert!((pvs.pv_essentials - 730.0).abs() < 1e-9);
    }

    #[test]
    fn income_in_flows_accumulate_by_year_and_others_are_excluded() {
        let mut s = CashflowSchedule::new();
        s.append(
            ym(2031, 1),
            flow(
                5000,
                Direction::In,
                CategoryFacet::Income,
                CurrencyFacet::Usd,
            ),
        );
        s.append(
            ym(2031, 2),
            flow(
                5000,
                Direction::In,
                CategoryFacet::Income,
                CurrencyFacet::Usd,
            ),
        );
        // Savings reclassification and discretionary spend are pocket moves /
        // throttleable — excluded from both sides.
        s.append(
            ym(2031, 3),
            flow(
                9999,
                Direction::Out,
                CategoryFacet::FutureSavings,
                CurrencyFacet::Usd,
            ),
        );
        s.append(
            ym(2031, 3),
            flow(
                9999,
                Direction::Out,
                CategoryFacet::Discretionary,
                CurrencyFacet::Usd,
            ),
        );
        let pvs = schedule_pvs(&s, ym(2030, 12), 0.0, 0.73);
        assert_eq!(pvs.pv_essentials, 0.0);
        let (gross, pv) = pvs.income_by_year[&2031];
        assert!((gross - 10_000.0).abs() < 1e-9);
        assert!((pv - 10_000.0).abs() < 1e-9);
    }

    #[test]
    fn flows_at_or_before_t0_are_excluded() {
        let mut s = CashflowSchedule::new();
        s.append(
            ym(2030, 1),
            flow(
                1000,
                Direction::Out,
                CategoryFacet::Essential,
                CurrencyFacet::Usd,
            ),
        );
        s.append(
            ym(2029, 6),
            flow(
                1000,
                Direction::Out,
                CategoryFacet::Essential,
                CurrencyFacet::Usd,
            ),
        );
        let pvs = schedule_pvs(&s, ym(2030, 1), 0.0, 0.73);
        assert_eq!(pvs.pv_essentials, 0.0);
    }

    // ---- net-of-tax income ----

    #[test]
    fn settled_tax_scales_the_year_it_lands_on() {
        let mut income = BTreeMap::new();
        income.insert(2031, (100_000.0, 90_000.0));
        income.insert(2032, (100_000.0, 85_000.0));
        let mut tax = BTreeMap::new();
        tax.insert(2031, 30_000.0); // 30% ⇒ year PV scales by 0.7
        let pv = pv_income_net(&income, &tax);
        assert!((pv - (90_000.0 * 0.7 + 85_000.0)).abs() < 1e-9);
    }

    #[test]
    fn tax_above_gross_floors_the_year_at_zero() {
        let mut income = BTreeMap::new();
        income.insert(2031, (10_000.0, 9_000.0));
        let mut tax = BTreeMap::new();
        tax.insert(2031, 20_000.0);
        assert_eq!(pv_income_net(&income, &tax), 0.0);
    }

    // ---- amortization math ----

    #[test]
    fn amortized_payment_matches_hand_computation() {
        // $100k, 12 months, 0% ⇒ $8,333.33/mo.
        assert!((amortized_payment(100_000.0, 0.0, 12) - 100_000.0 / 12.0).abs() < 1e-6);
        // Standard identity: PV of payments at the coupon = principal.
        let p = 500_000.0;
        let rate = 0.045;
        let n = 300;
        let pay = amortized_payment(p, rate, n);
        let i = (1.0_f64 + rate).powf(1.0 / 12.0) - 1.0;
        let pv: f64 = (1..=n).map(|m| pay / (1.0 + i).powi(m as i32)).sum();
        assert!(
            (pv - p).abs() < 1e-3,
            "PV(payments)@coupon = principal; got {pv}"
        );
    }

    #[test]
    fn amortized_balance_starts_at_principal_and_ends_at_zero() {
        let p = 500_000.0;
        let b0 = amortized_balance(p, 0.045, 300, 0);
        assert!((b0 - p).abs() < 1e-6);
        assert_eq!(amortized_balance(p, 0.045, 300, 300), 0.0);
        // Monotone decreasing.
        let b100 = amortized_balance(p, 0.045, 300, 100);
        let b200 = amortized_balance(p, 0.045, 300, 200);
        assert!(b0 > b100 && b100 > b200 && b200 > 0.0);
    }

    // ---- purchase legs ----

    fn purchase(price_cad: f64, sale: Option<u32>) -> EngagedPurchase {
        EngagedPurchase {
            phase: "family".into(),
            rung: 1,
            buy_month_offset: 36,
            sale_month_offset: sale,
            selling_cost_fraction: 0.05,
            price_cad,
            imputed_rent_monthly_cad: 6_000.0,
            carrying_cost_monthly_cad: 2_000.0,
            down_payment_fraction: 0.2,
            amortization_months: 300,
            transaction_cost_fraction: 0.03,
        }
    }

    #[test]
    fn purchase_net_pv_is_monotone_in_price() {
        let cheap = purchase_outlay(&purchase(1_000_000.0, None), 0.02, 0.045, 720, 0.73);
        let dear = purchase_outlay(&purchase(2_000_000.0, None), 0.02, 0.045, 720, 0.73);
        assert!(
            dear.net_pv_usd > cheap.net_pv_usd,
            "a dearer home must cost more: {} vs {}",
            dear.net_pv_usd,
            cheap.net_pv_usd
        );
    }

    #[test]
    fn financing_above_the_safe_rate_costs_more_than_all_cash_price() {
        // At mortgage rate == discount rate the mortgage leg PVs to the
        // principal; above it, financing is a real cost.
        let at_par = purchase_outlay(&purchase(2_000_000.0, None), 0.045, 0.045, 720, 0.73);
        let financed = purchase_outlay(&purchase(2_000_000.0, None), 0.02, 0.045, 720, 0.73);
        let price_usd = 2_000_000.0 * 0.73;
        let principal = price_usd * 0.8;
        // Par case: lump + mortgage PV ≈ discounted (down+txn) + principal·D(t*)…
        // just assert the financed case's mortgage leg exceeds the discounted
        // principal (the financing-spread cost the screen must not lose).
        let d36 = (1.0_f64 + 0.02).powf(-36.0 / 12.0);
        assert!(financed.mortgage_pv_usd > principal * d36 * 0.98);
        assert!(financed.mortgage_pv_usd > at_par.mortgage_pv_usd * 0.9);
    }

    #[test]
    fn dividend_offsets_and_sale_recovers() {
        let held = purchase_outlay(&purchase(2_000_000.0, None), 0.02, 0.045, 720, 0.73);
        let sold = purchase_outlay(&purchase(2_000_000.0, Some(240)), 0.02, 0.045, 720, 0.73);
        assert!(held.dividend_offset_pv_usd > 0.0);
        assert_eq!(held.sale_credit_pv_usd, 0.0);
        assert!(sold.sale_credit_pv_usd > 0.0);
        // The downsize sale recovers equity, so the sold phase nets cheaper
        // than holding to horizon…
        assert!(sold.net_pv_usd < held.net_pv_usd);
        // …but the screen credits no appreciation: recovery ≤ net-of-costs
        // t0 price.
        assert!(sold.sale_credit_pv_usd < 2_000_000.0 * 0.73 * 0.95);
    }

    #[test]
    fn purchase_past_horizon_contributes_nothing_material() {
        let mut p = purchase(2_000_000.0, None);
        p.buy_month_offset = 1000;
        let v = purchase_outlay(&p, 0.02, 0.045, 720, 0.73);
        // Clamped to horizon: no stream months, lump discounted at horizon.
        assert_eq!(v.buy_month_offset, 720);
        assert_eq!(v.mortgage_pv_usd, 0.0);
        assert_eq!(v.carrying_pv_usd, 0.0);
    }

    // ---- rung clamp (mirror of the strategy builder) ----

    use domain::currency::CAD;
    use domain::time::Timestamp;

    fn append_entry(log: &mut EventLog, phase: &str, rung: u8, windowed: bool, price: i64) {
        let ts = Timestamp::from_date(Date::from_ymd(2029, 1, 1).unwrap());
        let ev = CashflowEvent::HousingPurchaseConfigured {
            phase: phase.into(),
            rung,
            tier: cashflow::event::HousingTier::Floor,
            niceness_percentile: 50,
            world_b: false,
            purchase_month_offset: 36,
            sale_month_offset: None,
            selling_cost_fraction: 0.05,
            price: Currency::<CAD>::new(Decimal::from(price)),
            imputed_rent_monthly: Currency::<CAD>::new(Decimal::from(6_000)),
            carrying_cost_monthly: Currency::<CAD>::new(Decimal::from(2_000)),
            down_payment_fraction: 0.2,
            amortization_months: 300,
            term_months: 60,
            rate_spread_annual: 0.015,
            transaction_cost_fraction: 0.03,
            flex_buy_window: windowed.then_some((36, 120)),
        };
        let actor = events::Actor::System(events::SystemActor::Sampler(events::SamplerId(
            "test".into(),
        )));
        log.append(cashflow::codec::encode(&ev, EventId::new(), ts, ts, actor))
            .expect("append to in-memory log");
    }

    #[test]
    fn rung_selection_clamps_to_each_phase_top() {
        let mut log = EventLog::in_memory();
        append_entry(&mut log, "family", 1, true, 1_500_000);
        append_entry(&mut log, "family", 2, true, 2_500_000);
        // Rung 5 clamps to the phase top (2).
        let engaged = engaged_purchases(&log, 5);
        assert_eq!(engaged.len(), 1);
        assert_eq!(engaged[0].rung, 2);
        assert_eq!(engaged[0].price_cad, 2_500_000.0);
        // Rung 1 engages rung 1.
        let engaged = engaged_purchases(&log, 1);
        assert_eq!(engaged.len(), 1);
        assert_eq!(engaged[0].rung, 1);
    }

    #[test]
    fn windowless_entries_never_auto_engage() {
        let mut log = EventLog::in_memory();
        append_entry(&mut log, "family", 1, false, 1_500_000);
        assert!(engaged_purchases(&log, 1).is_empty());
    }

    // ---- composition ----

    #[test]
    fn empty_log_with_wealth_screens_safe() {
        let log = EventLog::in_memory();
        let v = build_with_taxes(
            &log,
            1_000_000.0,
            &FundedRatioParams::default(),
            &BTreeMap::new(),
        );
        assert!(v.ratio.is_infinite());
        assert_eq!(v.verdict, ScreenVerdict::Safe);
    }

    #[test]
    fn verdict_bands_partition_the_line() {
        assert_eq!(verdict(0.5, 0.98, 1.08), ScreenVerdict::Dead);
        assert_eq!(verdict(0.98, 0.98, 1.08), ScreenVerdict::Dead);
        assert_eq!(verdict(1.0, 0.98, 1.08), ScreenVerdict::Near);
        assert_eq!(verdict(1.08, 0.98, 1.08), ScreenVerdict::Safe);
        assert_eq!(verdict(2.0, 0.98, 1.08), ScreenVerdict::Safe);
    }
}
