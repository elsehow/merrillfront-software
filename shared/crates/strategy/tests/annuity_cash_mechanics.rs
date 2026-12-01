//! Directional validation probe for the annuity cash mechanics (n7b, ADR
//! 0051/0057). THIS is how correctness is proven — seed-robust economic
//! direction, NOT golden means.
//!
//! Annuity = longevity insurance, life-only (annuitized wealth leaves the
//! estate). So:
//!
//! - **fraction == 0 ⇒ byte-identical to the bare base** (the inert-overlay
//!   invariant): no premium `Trade`, no payout registration → identical path.
//! - **LONG life ⇒ the annuity raises sustainable consumption** (more realized
//!   spending over a long horizon — the payout funds consumption the bare arm
//!   must draw from the portfolio for), under TPAW AND SPAW.
//! - **EARLY death ⇒ the annuity LOWERS the bequest** (the premium is gone from
//!   the estate and the life-only payout stops at death — the bare arm kept the
//!   premium invested), under TPAW AND SPAW.
//!
//! Mortality is FORCED by a `ForcedDeathSampler` chained after the market
//! sampler (early-death arm emits `MemberDeceased` at a chosen month; long-life
//! arm emits nothing). The runner folds it at step 1 (truncating the annuity
//! stream + ending the path at the last death). Forcing death via the SAMPLER
//! — not a prior-log inject — is load-bearing: `HouseholdSnapshot::from_log`
//! does not date-gate `MemberDeceased`, so a prior-log death would mark the
//! member dead from path init. A flat, positive market keeps the arithmetic
//! clean.

use cashflow::{CashflowEvent, CategoryFacet, TaxFacet};
use domain::currency::{Currency, USD};
use domain::id::{EventId, HouseholdId, MemberId};
use domain::sex::Sex;
use domain::time::Date;
use events::{Actor, EventLog};
use plan::{HouseholdEvent, build_event};
use rust_decimal::Decimal;
use sim::action::Action;
use sim::strategy::Strategy;
use sim::{BlockBootstrapSampler, MCRunner, PortfolioState};
use strategy::annuity::WithAnnuity;
use strategy::annuity::policy::{AnnuitantMember, AnnuityPolicy};
use strategy::annuity::product::SpiaProduct;
use testkit::{
    ForcedDeathSampler, MarketPlusDeath, MonthlyExpense, ViewParts, append_birthed, append_founded,
    append_marriage, append_partner_added, append_recurring_expense, block1_sampler,
    essential_usd_facets, flat_series, ingest_actor, pricing_mortality_sampler, spaw_with,
    tpaw_with, ts, ymd,
};

use test_support::monthly_turns;
const HORIZON: usize = 360; // 30y
const START: (i32, u32) = (2026, 1);
const INITIAL_BALANCE: f64 = 1_000_000.0;
const PURCHASE_OFFSET: u32 = 12; // buy at year 1
const FRACTION: f64 = 0.5;
const DOB: (i32, u32, u32) = (1961, 1, 1); // age 65 at start

/// Annualize a monthly rate `(1 + m)^12 − 1` — the test-local mirror of
/// `strategy::annuity::build::annualize_monthly` (which is `pub(crate)`, so not
/// visible across the integration-test crate boundary). Used to build
/// equal-`r_nom` markets that differ only in realized inflation (yq8k.1) under
/// the unit convention `r_nom = real_annual + annualize(inflation_monthly)`.
fn annualize_monthly(monthly: f64) -> f64 {
    (1.0 + monthly).powi(12) - 1.0
}

fn actor() -> Actor {
    ingest_actor()
}

/// A single-member household: Founded + Birthed (age 65 at start) + a modest
/// essential expense stream so the consuming strategy has a target to fund.
/// Death is NOT injected here — it is forced DURING the run by the
/// [`ForcedDeathSampler`] so the runner folds it the right turn (a
/// prior-log `MemberDeceased` would mark the member dead from path init,
/// since `HouseholdSnapshot::from_log` does not date-gate it).
fn household_log() -> (EventLog, HouseholdId, MemberId) {
    let mut log = EventLog::in_memory();
    let hh = HouseholdId::new();
    let member = MemberId::new();
    let founding = ts(START.0, START.1);
    append_founded(&mut log, hh, member, founding, &actor());
    append_birthed(&mut log, member, ymd(DOB), Sex::Male, founding, &actor());
    // Essential expense $3,000/mo for the whole horizon (gives the strategy a
    // consumption floor; the annuity payout offsets the portfolio draw for it).
    append_recurring_expense(
        &mut log,
        MonthlyExpense {
            payer: member,
            amount: 3_000,
            category: "essential",
            start: founding.date(),
            end: None,
            facets: essential_usd_facets(),
        },
        founding,
        &actor(),
    );
    (log, hh, member)
}

/// Market with constant per-month stock/bond returns and the given constant
/// `real_rate` + `inflation` legs. A constant series ⇒ deterministic cumulative
/// inflation (independent of the bootstrap seed), so a two-market comparison
/// isolates the realized-inflation effect cleanly. `flat_market` is the
/// zero-rate / zero-inflation case (real == nominal).
fn market_with(real_rate: f64, inflation: f64) -> BlockBootstrapSampler {
    block1_sampler(
        flat_series(0.004, 0.002, real_rate, inflation),
        ts(START.0, START.1),
        "annuity-probe-market",
    )
}

/// Flat market: a ~4%/yr nominal rate (real-rate 0.04, zero inflation → real ==
/// nominal). Since yq8k.2 (ADR 0061 §2) `AnnuityPolicy::price` reads the path's
/// nominal rate at `t*` from THIS market, so the rate legs must be present and
/// non-zero to keep the directional tests' pricing sensible — `real_rate 0.04`
/// reproduces the prior hardcoded `r̄_nom = 0.04` the `annuity(...)` helper used
/// to inject. Zero inflation keeps real == nominal (no payout erosion), so the
/// long-life / early-death direction tests are unaffected by deflation.
fn flat_market() -> BlockBootstrapSampler {
    market_with(0.04, 0.0)
}

/// Build the annuity component (single-life degenerate — one member).
fn annuity(member: MemberId, product: SpiaProduct, fraction: f64) -> AnnuityPolicy {
    let member = AnnuitantMember {
        id: member,
        sex: Sex::Male,
        dob: ymd(DOB),
        multiplier: 1.0,
    };
    AnnuityPolicy::new(
        vec![member],
        fraction,
        PURCHASE_OFFSET,
        product,
        0.06, // λ
        0.04, // r̄_nom
        0.0,  // π̄ (flat synthetic market) → real == nominal
        pricing_mortality_sampler(),
        ts(START.0, START.1),
        HORIZON as u32,
        domain::currency::CurrencyFacet::Usd,
        0.0, // floor_responsiveness_k (4bnu probe; inert)
    )
}

/// `annuity(...)` with an explicit purchase `offset` and `horizon` (months) — O1
/// varies the offset while holding `payout_months = horizon − offset` equal
/// across arms (so the nominal payout `c` is identical and the comparison
/// isolates the deflation anchor, not the annuity factor).
fn annuity_at(
    member: MemberId,
    product: SpiaProduct,
    fraction: f64,
    offset: u32,
    horizon: u32,
) -> AnnuityPolicy {
    let member = AnnuitantMember {
        id: member,
        sex: Sex::Male,
        dob: ymd(DOB),
        multiplier: 1.0,
    };
    AnnuityPolicy::new(
        vec![member],
        fraction,
        offset,
        product,
        0.06,
        0.04,
        0.0,
        pricing_mortality_sampler(),
        ts(START.0, START.1),
        horizon,
        domain::currency::CurrencyFacet::Usd,
        0.0, // floor_responsiveness_k (4bnu probe; inert)
    )
}

/// A two-member household: Founded + two Birthed (both age 65 at start) + a
/// shared essential expense. Used by the J&S-100 survivorship test, where
/// `reregister_annuities_to_survivor` is the code under test.
fn household_log_two_member() -> (EventLog, HouseholdId, MemberId, MemberId) {
    let mut log = EventLog::in_memory();
    let hh = HouseholdId::new();
    let m0 = MemberId::new();
    let m1 = MemberId::new();
    let founding = ts(START.0, START.1);
    append_founded(&mut log, hh, m0, founding, &actor());
    append_birthed(&mut log, m0, ymd(DOB), Sex::Male, founding, &actor());
    append_birthed(&mut log, m1, ymd(DOB), Sex::Female, founding, &actor());
    // m0 is the founding member (known via `Founded`); m1 must be ADDED to the
    // household via a HouseholdEvent (the projection registers members from
    // Founded / MemberAdded / ChildBorn, NOT from PersonEvent::Birthed), and
    // marriage recorded so `surviving_spouse_of` resolves the J&S survivor.
    append_partner_added(&mut log, hh, m1, founding, &actor());
    append_marriage(&mut log, hh, (m0, m1), founding, &actor());
    append_recurring_expense(
        &mut log,
        MonthlyExpense {
            payer: m0,
            amount: 3_000,
            category: "essential",
            start: founding.date(),
            end: None,
            facets: essential_usd_facets(),
        },
        founding,
        &actor(),
    );
    (log, hh, m0, m1)
}

/// A J&S-100 annuity: tagged `tagged` (the truncation key), paying while EITHER
/// `tagged` or `other` is alive (`Condition::AnyMemberAlive([tagged, other])`).
fn annuity_joint(
    tagged: MemberId,
    other: MemberId,
    product: SpiaProduct,
    fraction: f64,
) -> AnnuityPolicy {
    let mk = |id| AnnuitantMember {
        id,
        sex: Sex::Male,
        dob: ymd(DOB),
        multiplier: 1.0,
    };
    // members[0] is the tagged member (policy.rs tags members[0]).
    AnnuityPolicy::new(
        vec![mk(tagged), mk(other)],
        fraction,
        PURCHASE_OFFSET,
        product,
        0.06,
        0.04,
        0.0,
        pricing_mortality_sampler(),
        ts(START.0, START.1),
        HORIZON as u32,
        domain::currency::CurrencyFacet::Usd,
        0.0, // floor_responsiveness_k (4bnu probe; inert)
    )
}

/// Realized annuity-payout schedule by month: for each month offset `m` from
/// the start, the `(total_real_amount, set_of_tagged_members)` of the live
/// `annuity_payout` streams, read by re-projecting the result log exactly as
/// the scorer does (`schedule_from_log`, which applies `MemberDeceased`
/// truncation). This is what proves J&S continuity month-by-month.
fn realized_annuity_schedule(log: &EventLog) -> Vec<(f64, std::collections::BTreeSet<MemberId>)> {
    use cashflow::{Direction, YearMonth, schedule_from_log};
    let horizon_end = Date::from_ymd(2200, 1, 1).unwrap();
    let schedule = schedule_from_log(log, horizon_end);
    let origin = YearMonth::new(START.0, START.1).unwrap();
    (0..HORIZON)
        .map(|m| {
            let ym = origin.add_months(m);
            let flows = schedule.flows_at(ym);
            let mut total = 0.0;
            let mut members = std::collections::BTreeSet::new();
            for f in flows {
                if f.direction != Direction::In {
                    continue;
                }
                // schedule_from_log preserves the stream's FacetBag; the annuity
                // payout is CategoryFacet::Income. Since n4fo (ADR 0062) the runner
                // SPLITS each payout into a tax-free return-of-basis segment
                // (TaxFacet::TaxFree) and a taxable segment
                // (TaxFacet::NonQualifiedAnnuityPayout) that SUM to the full
                // payment — so match BOTH facets (not TaxFree alone) to recover the
                // full real amount. The two-member plan has no salary, so Income/In
                // here is exactly the annuity.
                let is_annuity_income = f.facets.category == CategoryFacet::Income
                    && matches!(
                        f.facets.tax,
                        TaxFacet::TaxFree | TaxFacet::NonQualifiedAnnuityPayout
                    );
                if is_annuity_income {
                    total += f.amount.to_f64_lossy();
                    members.insert(f.member);
                }
            }
            (total, members)
        })
        .collect()
}

// ---- TPAW / SPAW consuming bases (withdrawal from month 0) ------------------

fn tpaw_base() -> strategy::tpaw::strategy::TpawStrategy {
    use strategy::tpaw::single_month::TpawRunParams;
    tpaw_with(
        "probe-tpaw",
        HORIZON,
        START,
        TpawRunParams {
            withdrawal_start_month: 0, // retired: consume from month 0
            discretionary_spending_ceiling: None,
            discretionary_spending_floor: None,
            funding_rule: Default::default(),
        },
        vec![0.0; HORIZON],     // income (annuity payout arrives via the log)
        vec![3_000.0; HORIZON], // essential target
        vec![0.0; HORIZON],     // flexible
    )
}

fn spaw_base() -> strategy::spaw::SpawStrategy {
    use strategy::spaw::single_month::SpawRunParams;
    spaw_with(
        "probe-spaw",
        HORIZON,
        START,
        SpawRunParams {
            withdrawal_start_month: 0,
            discretionary_spending_ceiling: None,
            discretionary_spending_floor: None,
            stock_allocation_by_mfn: vec![0.5_f32; HORIZON],
        },
        vec![0.0; HORIZON],
        vec![3_000.0; HORIZON],
        vec![0.0; HORIZON],
    )
}

// ---- Run helpers ------------------------------------------------------------

struct Outcome {
    terminal_wealth: f64,
    /// Total realized withdrawal (consumption funded from the portfolio) over
    /// the lived path.
    total_withdrawn: f64,
    /// Total annuity payout income credited over the lived path (read from the
    /// synthesized RecurringIncomeStarted streams in the result log).
    total_annuity_income: f64,
    /// Per-segment annuity payout streams as `(start, lived-clamped end,
    /// per-month amount)`, for windowed real-income probes (O1 anchor check).
    annuity_segments: Vec<(Date, Date, f64)>,
    /// Nominal payout `c` of the annuity contract, read from its registration
    /// (`nominal_at_purchase`). The premium — hence `c` — is path-dependent (a
    /// fraction of the portfolio balance at purchase), so O1 normalizes realized
    /// real income by it to compare real income PER NOMINAL DOLLAR across offsets.
    annuity_nominal_at_purchase: f64,
    /// Per-month realized cumulative price level `P(m)` over the lived path
    /// (`P(0)=1`), exposed by the runner on `PathResult` (ADR 0064). The
    /// `RecurringIncomeStarted` annuity amounts are now NOMINAL (Task 3), so the
    /// windowed real-income helpers divide each month's payout by `P(m)` to
    /// recover REAL income — the same deflation `CashflowView` applies for the
    /// planner. Used by `annuity_income_in_window` (O1) and the inflation-erosion
    /// probe.
    realized_price_level: std::collections::BTreeMap<cashflow::schedule::YearMonth, f64>,
    withdrawals: Vec<f64>,
}

fn run<St: Strategy>(
    strategy: St,
    prior: &EventLog,
    hh: HouseholdId,
    member: MemberId,
    death_month: Option<usize>,
    seed: u64,
) -> Outcome {
    run_in_market(
        strategy,
        prior,
        hh,
        member,
        death_month,
        seed,
        flat_market(),
    )
}

fn run_in_market<St: Strategy>(
    strategy: St,
    prior: &EventLog,
    hh: HouseholdId,
    member: MemberId,
    death_month: Option<usize>,
    seed: u64,
    market: BlockBootstrapSampler,
) -> Outcome {
    let chain = MarketPlusDeath {
        market,
        death: ForcedDeathSampler {
            household: hh,
            member,
            death_month,
        },
    };
    let runner = MCRunner::with_strategy_and_portfolio(
        chain,
        strategy,
        monthly_turns(START, HORIZON),
        PortfolioState::new(INITIAL_BALANCE, 0.5),
    );
    let result = runner.run_path(prior, seed);
    let withdrawals: Vec<f64> = result
        .log
        .iter()
        .filter_map(|env| {
            if !env.variant.starts_with("Action::Withdrawal") {
                return None;
            }
            match sim::action::codec::decode(env) {
                Ok(Action::Withdrawal(wd)) => {
                    use rust_decimal::prelude::ToPrimitive;
                    wd.total().amount().to_f64()
                }
                _ => None,
            }
        })
        .collect();
    // REALIZED annuity payout total (S4): sum the synthesized `annuity_payout`
    // streams' per-month amounts over their active spans, but CLAMP each span's
    // end to the LIVED horizon — the path ends at the last `MemberDeceased`
    // (mortality truncates the stream), so the face-span `end` overstates the
    // realized payout on an early-death path. The lived-end is the last death
    // month in the result log, or the final turn if the household survives.
    let last_death_date: Option<Date> = result
        .log
        .iter()
        .filter(|e| e.variant == plan::codec::household::MEMBER_DECEASED_VARIANT)
        .map(|e| e.occurred_at.date())
        .max();
    let horizon_end_date = monthly_turns(START, HORIZON)[HORIZON - 1].date();
    let lived_end_date = last_death_date.unwrap_or(horizon_end_date);
    // Realized price-level series `P(m)` the runner accumulated per-turn (ADR
    // 0064), as f64 keyed by YearMonth. The annuity `RecurringIncomeStarted`
    // amounts are NOMINAL (Task 3), so we deflate by `P(m)` to recover REAL
    // income (the `CashflowView`'s read-time deflation does NOT touch these raw
    // event reads). Months absent fall back to 1.0 (no inflation).
    let realized_price_level: std::collections::BTreeMap<cashflow::schedule::YearMonth, f64> = {
        use rust_decimal::prelude::ToPrimitive;
        result
            .realized_price_level_by_month
            .iter()
            .map(|(ym, p)| (*ym, p.to_f64().unwrap_or(1.0)))
            .collect()
    };
    let mut total_annuity_income = 0.0;
    let mut annuity_segments: Vec<(Date, Date, f64)> = Vec::new();
    for env in result.log.iter() {
        if env.variant != "CashflowEvent::RecurringIncomeStarted" {
            continue;
        }
        if let Ok(CashflowEvent::RecurringIncomeStarted {
            category,
            amount_per_period,
            start,
            end,
            ..
        }) = cashflow::codec::decode(env)
        {
            if !category.starts_with("annuity_payout") {
                continue;
            }
            let amt = amount_per_period.to_f64_lossy();
            // Realized span: [start, min(end, lived_end)]. A stream starting
            // after the lived-end contributes nothing (negative span → 0).
            let s = start;
            let face_end = end.unwrap_or(horizon_end_date);
            let e = min_date(face_end, lived_end_date);
            // REAL income: Σ_{month m in [s, e]} amt / P(m). The NOMINAL face
            // amount `amt` is deflated month-by-month — reproducing the OLD
            // pre-deflated real amounts (old events were nominal / realized
            // price_level), so the directional probes hold; on flat / zero-
            // inflation markets P≡1, so this is byte-identical to `amt * months`.
            total_annuity_income += deflate_span(s, e, amt, &realized_price_level);
            annuity_segments.push((s, e, amt));
        }
    }
    // Nominal payout `c` from the annuity's registration (for O1 normalization).
    let annuity_nominal_at_purchase: f64 = result
        .log
        .iter()
        .filter(|env| env.variant == "Action::RegisterCashflowStream")
        .find_map(|env| match sim::action::codec::decode(env) {
            Ok(Action::RegisterCashflowStream(reg))
                if reg.category.starts_with("annuity_payout") =>
            {
                use rust_decimal::prelude::ToPrimitive;
                reg.nominal_at_purchase.amount().to_f64()
            }
            _ => None,
        })
        .unwrap_or(0.0);
    Outcome {
        terminal_wealth: result.portfolio_state.total_balance(),
        total_withdrawn: withdrawals.iter().sum(),
        total_annuity_income,
        annuity_segments,
        annuity_nominal_at_purchase,
        realized_price_level,
        withdrawals,
    }
}

/// Sum REAL income over the inclusive month span `[s, e]`: `Σ_m amt / P(m)`,
/// where `P(m)` is the realized cumulative price level (fallback 1.0 for months
/// absent). The annuity `RecurringIncomeStarted` amount `amt` is NOMINAL (Task
/// 3); this deflates it month-by-month to real-t0 dollars — the harness analogue
/// of the `CashflowView`'s read-time deflation (ADR 0064). On flat / zero-
/// inflation markets `P≡1` ⇒ identical to `amt * month_span(s, e)`.
fn deflate_span(
    s: Date,
    e: Date,
    amt: f64,
    prices: &std::collections::BTreeMap<cashflow::schedule::YearMonth, f64>,
) -> f64 {
    use cashflow::schedule::YearMonth;
    let n = month_span(s, e); // inclusive; 0 when e < s
    let start_ym = YearMonth::from_date(s);
    (0..n.max(0))
        .map(|k| {
            let ym = start_ym.add_months(k as usize);
            let p = prices.get(&ym).copied().unwrap_or(1.0);
            if p > 0.0 { amt / p } else { amt }
        })
        .sum()
}

fn month_span(a: Date, b: Date) -> i64 {
    let am = a.year() as i64 * 12 + a.month() as i64;
    let bm = b.year() as i64 * 12 + b.month() as i64;
    (bm - am + 1).max(0)
}

/// Earlier of two month-grain dates (by year-month).
fn min_date(a: Date, b: Date) -> Date {
    let am = a.year() as i64 * 12 + a.month() as i64;
    let bm = b.year() as i64 * 12 + b.month() as i64;
    if am <= bm { a } else { b }
}

/// Later of two month-grain dates (by year-month).
fn max_date(a: Date, b: Date) -> Date {
    let am = a.year() as i64 * 12 + a.month() as i64;
    let bm = b.year() as i64 * 12 + b.month() as i64;
    if am >= bm { a } else { b }
}

/// Sum realized REAL annuity income over the inclusive month window `[lo, hi]`,
/// intersecting each `(start, end, per_month_NOMINAL_amount)` segment with the
/// window and deflating each in-window month by `P(m)` (`prices`, fallback 1.0).
/// The segment amounts are NOMINAL (Task 3), so `Σ_m amt / P(m)` over the
/// intersection recovers REAL income (ADR 0064). The per-year annuity segments
/// are contiguous and non-overlapping, so the inclusive span over the
/// intersection sums cleanly with no gaps or double-counting. Used to isolate
/// the deflation anchor over a shared calendar window (O1): full-span totals are
/// confounded by each arm's calendar span. Under t0-anchoring, real income per
/// nominal dollar over a shared window is offset-invariant ⇒ ratio ≈ 1.0.
fn annuity_income_in_window(
    segments: &[(Date, Date, f64)],
    lo: Date,
    hi: Date,
    prices: &std::collections::BTreeMap<cashflow::schedule::YearMonth, f64>,
) -> f64 {
    segments
        .iter()
        .map(|(s, e, amt)| {
            let a = max_date(*s, lo);
            let b = min_date(*e, hi);
            deflate_span(a, b, *amt, prices)
        })
        .sum()
}

// ----------------------------------------------------------------------------
// (1) fraction == 0 ⇒ byte-identical to bare base
// ----------------------------------------------------------------------------

#[test]
fn fraction_zero_tpaw_is_byte_identical_to_bare() {
    let (log, hh, m) = household_log();
    let seed = 7;
    // Bare base vs the inert (None) overlay — the `fraction == 0` short-circuit
    // in `from_params` produces exactly this `None`. Long-life (no death) so the
    // whole path is exercised.
    let bare = run(tpaw_base(), &log, hh, m, None, seed);
    let inert = run(WithAnnuity::new(tpaw_base(), None), &log, hh, m, None, seed);
    assert_eq!(
        bare.terminal_wealth.to_bits(),
        inert.terminal_wealth.to_bits(),
        "inert (None) overlay must be byte-identical to bare TPAW"
    );
    assert_eq!(bare.withdrawals.len(), inert.withdrawals.len());
    for (i, (a, b)) in bare
        .withdrawals
        .iter()
        .zip(inert.withdrawals.iter())
        .enumerate()
    {
        assert_eq!(a.to_bits(), b.to_bits(), "withdrawal {i} differs");
    }
}

#[test]
fn fraction_zero_emits_no_annuity_actions() {
    // A WithAnnuity::new(base, None) must emit zero Trade / RegisterCashflowStream
    // envelopes — the inert-overlay invariant at the action level.
    let (log, hh, m) = household_log();
    let chain = MarketPlusDeath {
        market: flat_market(),
        death: ForcedDeathSampler {
            household: hh,
            member: m,
            death_month: None,
        },
    };
    let runner = MCRunner::with_strategy_and_portfolio(
        chain,
        WithAnnuity::new(tpaw_base(), None),
        monthly_turns(START, HORIZON),
        PortfolioState::new(INITIAL_BALANCE, 0.5),
    );
    let result = runner.run_path(&log, 7);
    let n_trade = result
        .log
        .iter()
        .filter(|e| e.variant == "Action::Trade")
        .count();
    let n_reg = result
        .log
        .iter()
        .filter(|e| e.variant == "Action::RegisterCashflowStream")
        .count();
    assert_eq!(n_trade, 0, "inert overlay emits no Trade");
    assert_eq!(n_reg, 0, "inert overlay emits no RegisterCashflowStream");
}

// ----------------------------------------------------------------------------
// (2) the annuity FIRES: premium Trade + payout registration appear at t*
// ----------------------------------------------------------------------------

#[test]
fn annuity_fires_premium_trade_and_registration_at_purchase() {
    let (log, hh, m) = household_log();
    let chain = MarketPlusDeath {
        market: flat_market(),
        death: ForcedDeathSampler {
            household: hh,
            member: m,
            death_month: None,
        },
    };
    let runner = MCRunner::with_strategy_and_portfolio(
        chain,
        WithAnnuity::new(
            tpaw_base(),
            Some(annuity(m, SpiaProduct::Nominal, FRACTION)),
        ),
        monthly_turns(START, HORIZON),
        PortfolioState::new(INITIAL_BALANCE, 0.5),
    );
    let result = runner.run_path(&log, 7);
    let n_trade = result
        .log
        .iter()
        .filter(|e| e.variant == "Action::Trade")
        .count();
    let n_reg = result
        .log
        .iter()
        .filter(|e| e.variant == "Action::RegisterCashflowStream")
        .count();
    assert!(n_trade >= 1, "premium Trade must fire (got {n_trade})");
    assert_eq!(
        n_reg, 1,
        "exactly one payout registration at t* (got {n_reg})"
    );
    // The premium Trade(s) occur at t* = month PURCHASE_OFFSET.
    let t_star = monthly_turns(START, HORIZON)[PURCHASE_OFFSET as usize];
    let trade_at_tstar = result
        .log
        .iter()
        .any(|e| e.variant == "Action::Trade" && e.occurred_at == t_star);
    assert!(trade_at_tstar, "premium Trade must occur at t*");
}

// ----------------------------------------------------------------------------
// (3) LONG life ⇒ annuity raises sustainable consumption (TPAW + SPAW)
// ----------------------------------------------------------------------------

fn long_life_consumption_rises<F, St>(product: SpiaProduct, make: F)
where
    F: Fn(Option<AnnuityPolicy>) -> St,
    St: Strategy,
{
    let (log, hh, m) = household_log(); // survives the horizon (no forced death)
    let seed = 7;
    let bare = run(make(None), &log, hh, m, None, seed);
    let with_ann = run(
        make(Some(annuity(m, product, FRACTION))),
        &log,
        hh,
        m,
        None,
        seed,
    );

    // Sanity: the annuity actually pays a positive income stream over the long
    // horizon (separate from the consumption comparison below).
    assert!(
        with_ann.total_annuity_income > 0.0,
        "annuity must pay income over a long life (got {})",
        with_ann.total_annuity_income
    );
    // Sustainable consumption (the HONEST single-account measure, S2): the
    // annuity payout credits the portfolio balance and the consuming strategy
    // draws against that higher balance, so the realized portfolio WITHDRAWAL
    // itself rises — the payout flows in→balance→out. We compare
    // `total_withdrawn` DIRECTLY (NOT withdrawn + annuity_income, which would
    // double-count the same dollars: the income is already inside `withdrawn`
    // via the balance). Observed margins (seed 7): Nominal TPAW
    // 1.64M→1.88M, SPAW 1.44M→1.83M; Graded TPAW 1.44M→1.94M.
    assert!(
        with_ann.total_withdrawn > bare.total_withdrawn,
        "LONG life: annuity must raise sustainable consumption (realized \
         withdrawals). bare={}, with_annuity={} (annuity_income={})",
        bare.total_withdrawn,
        with_ann.total_withdrawn,
        with_ann.total_annuity_income
    );
}

#[test]
fn tpaw_long_life_annuity_raises_consumption() {
    long_life_consumption_rises(SpiaProduct::Nominal, |a| WithAnnuity::new(tpaw_base(), a));
}

#[test]
fn spaw_long_life_annuity_raises_consumption() {
    long_life_consumption_rises(SpiaProduct::Nominal, |a| WithAnnuity::new(spaw_base(), a));
}

/// N5: exercise GradedSpia end-to-end (escalator's real drift through
/// synthesize→fold→consumption), not just in the determinism test.
#[test]
fn tpaw_long_life_graded_annuity_raises_consumption() {
    long_life_consumption_rises(SpiaProduct::Graded, |a| WithAnnuity::new(tpaw_base(), a));
}

// ----------------------------------------------------------------------------
// (W1 / yq8k.2) path-dependent pricing: buying at a HIGHER rate prices a HIGHER
// payout. `AnnuityPolicy::price` reads the path's nominal rate at t* from the
// live market (ADR 0061 §2). Two markets with the SAME inflation (0) but
// different real_rate → different r_nom; the higher-rate market discounts the
// payout stream harder → a lower annuity factor → a HIGHER constant payout per
// premium → more total annuity income over a long life. Holding inflation at 0
// keeps real == nominal in both, so the gap is the rate-pricing effect alone,
// not deflation. RED before yq8k.2 (price used the hardcoded r̄_nom=0.04 in
// `annuity(...)`, identical in both markets); GREEN after.
// ----------------------------------------------------------------------------

#[test]
fn annuity_priced_higher_when_purchased_at_higher_rate() {
    let (log, hh, m) = household_log(); // long life — annuity pays over the horizon
    let seed = 7;
    let low_rate = run_in_market(
        WithAnnuity::new(
            tpaw_base(),
            Some(annuity(m, SpiaProduct::Nominal, FRACTION)),
        ),
        &log,
        hh,
        m,
        None,
        seed,
        market_with(0.0, 0.0), // r_nom = 0 (low rate), zero inflation
    );
    let high_rate = run_in_market(
        WithAnnuity::new(
            tpaw_base(),
            Some(annuity(m, SpiaProduct::Nominal, FRACTION)),
        ),
        &log,
        hh,
        m,
        None,
        seed,
        market_with(0.04, 0.0), // r_nom = 0.04 (high rate), zero inflation
    );
    assert!(
        high_rate.total_annuity_income > low_rate.total_annuity_income,
        "annuity bought at a HIGHER path rate must pay MORE total income \
         (higher r_nom → harder discount → lower factor → higher payout per \
         premium; ADR 0061 §2): low_rate(r_nom=0)={}, high_rate(r_nom=0.04)={}",
        low_rate.total_annuity_income,
        high_rate.total_annuity_income,
    );
}

// ----------------------------------------------------------------------------
// (W1 / yq8k.1) path-realized inflation: a NOMINAL SPIA's REAL payout erodes
// faster under higher REALIZED inflation. Today the synthesis deflates by the
// policy's mean π̄ (here 0), ignoring the market's realized inflation, so the two
// markets give IDENTICAL real income — the bug (ADR 0061). Pricing is unchanged
// in this cut (yq8k.1 only), so the premium→c is the same in both markets and
// the only difference is realized deflation.
// ----------------------------------------------------------------------------

#[test]
fn nominal_annuity_real_income_falls_under_higher_realized_inflation() {
    let (log, hh, m) = household_log(); // long life — annuity pays over the horizon
    let seed = 7;
    // EQUAL-r_nom markets that differ ONLY in realized inflation, so the
    // comparison isolates path-realized deflation (yq8k.1) and is NOT confounded
    // by the path-dependent pricing introduced in yq8k.2 (ADR 0061 §2). Since
    // `r_nom = real_rate_annual + annualize(inflation_monthly)`, holding `r_nom`
    // fixed at `R` while raising the monthly inflation leg requires lowering the
    // real-rate leg by the same annualized amount:
    //   low  = market_with(R,                          0.0)    → r_nom = R, no erosion
    //   high = market_with(R − annualize(0.002),       0.002)  → r_nom = R, erodes
    // Both price IDENTICALLY (same r_nom → same c); only `high` deflates the real
    // payout. So a strict `high < low` proves erosion, not a pricing artefact.
    const R: f64 = 0.04;
    let low = run_in_market(
        WithAnnuity::new(
            tpaw_base(),
            Some(annuity(m, SpiaProduct::Nominal, FRACTION)),
        ),
        &log,
        hh,
        m,
        None,
        seed,
        market_with(R, 0.0), // r_nom = R, zero realized inflation
    );
    let high = run_in_market(
        WithAnnuity::new(
            tpaw_base(),
            Some(annuity(m, SpiaProduct::Nominal, FRACTION)),
        ),
        &log,
        hh,
        m,
        None,
        seed,
        market_with(R - annualize_monthly(0.002), 0.002), // r_nom = R, ~2.4%/yr realized inflation
    );
    assert!(
        high.total_annuity_income < low.total_annuity_income,
        "nominal SPIA real income must FALL under higher realized inflation \
         (path-realized deflation, yq8k.1), with pricing held fixed (equal r_nom): \
         low(0% infl)={}, high(>0 infl)={}",
        low.total_annuity_income,
        high.total_annuity_income,
    );
}

// ----------------------------------------------------------------------------
// (4) EARLY death ⇒ annuity LOWERS bequest (TPAW + SPAW) — life-only insurance
// ----------------------------------------------------------------------------

fn early_death_lowers_bequest<F, St>(make: F)
where
    F: Fn(Option<AnnuityPolicy>) -> St,
    St: Strategy,
{
    // Death at month 30 — shortly after the year-1 purchase, so the premium has
    // barely begun paying out: annuitized wealth is gone from the estate. Death
    // is forced DURING the run by the chain's ForcedDeathSampler.
    const DEATH: usize = 30;
    let (log, hh, m) = household_log();
    let seed = 7;
    let bare = run(make(None), &log, hh, m, Some(DEATH), seed);
    let with_ann = run(
        make(Some(annuity(m, SpiaProduct::Nominal, FRACTION))),
        &log,
        hh,
        m,
        Some(DEATH),
        seed,
    );

    assert!(
        with_ann.terminal_wealth < bare.terminal_wealth,
        "EARLY death: annuity must LOWER the bequest (life-only: the premium left \
         the estate and the payout stops at death). bare={}, with_annuity={}",
        bare.terminal_wealth,
        with_ann.terminal_wealth
    );
}

#[test]
fn tpaw_early_death_annuity_lowers_bequest() {
    early_death_lowers_bequest(|a| WithAnnuity::new(tpaw_base(), a));
}

#[test]
fn spaw_early_death_annuity_lowers_bequest() {
    early_death_lowers_bequest(|a| WithAnnuity::new(spaw_base(), a));
}

// ----------------------------------------------------------------------------
// (5) determinism: same seed ⇒ byte-identical
// ----------------------------------------------------------------------------

#[test]
fn annuity_arm_is_seed_deterministic() {
    let (log, hh, m) = household_log();
    let a = run(
        WithAnnuity::new(tpaw_base(), Some(annuity(m, SpiaProduct::Graded, FRACTION))),
        &log,
        hh,
        m,
        None,
        7,
    );
    let b = run(
        WithAnnuity::new(tpaw_base(), Some(annuity(m, SpiaProduct::Graded, FRACTION))),
        &log,
        hh,
        m,
        None,
        7,
    );
    assert_eq!(a.terminal_wealth.to_bits(), b.terminal_wealth.to_bits());
    assert_eq!(a.total_annuity_income, b.total_annuity_income);
}

// ----------------------------------------------------------------------------
// (6) J&S-100 survivorship (the real two-member household) — S3(b).
// Exercises `reregister_annuities_to_survivor`, which the single-member tests
// never reach.
// ----------------------------------------------------------------------------

/// Run a two-member household with a joint annuity, forcing `kill`'s death at
/// `death_month`, and return the realized per-month annuity-payout schedule
/// (amount + tagged member set, after `MemberDeceased` truncation).
fn run_two_member_js100(
    hh: HouseholdId,
    tagged: MemberId,
    other: MemberId,
    kill: MemberId,
    death_month: usize,
    log: &EventLog,
) -> Vec<(f64, std::collections::BTreeSet<MemberId>)> {
    let chain = MarketPlusDeath {
        market: flat_market(),
        death: ForcedDeathSampler {
            household: hh,
            member: kill,
            death_month: Some(death_month),
        },
    };
    let strategy = WithAnnuity::new(
        tpaw_base(),
        Some(annuity_joint(tagged, other, SpiaProduct::Nominal, FRACTION)),
    );
    let runner = MCRunner::with_strategy_and_portfolio(
        chain,
        strategy,
        monthly_turns(START, HORIZON),
        PortfolioState::new(INITIAL_BALANCE, 0.5),
    );
    let result = runner.run_path(log, 7);
    realized_annuity_schedule(&result.log)
}

#[test]
fn js100_payout_continues_to_survivor_gaplessly_when_tagged_member_dies() {
    // Annuity tagged member0; force member0's death at month 60 with member1
    // alive. J&S-100 ⇒ the payout must NOT stop at member0's death: the residual
    // re-registers to member1 and pays the death month onward, GAPLESSLY and at
    // the SAME year-indexed amount, until member1's death/horizon.
    const DEATH: usize = 60;
    let (log, hh, m0, m1) = household_log_two_member();
    let sched = run_two_member_js100(hh, m0, m1, m0, DEATH, &log);

    // The payout is active right up to and including the death month, and keeps
    // going after — no gap at DEATH (the bug S3(a) fixed). First payout is at
    // PURCHASE_OFFSET+1.
    let first_payout = PURCHASE_OFFSET as usize + 1;
    let amt_before = sched[DEATH - 1].0;
    let amt_at_death = sched[DEATH].0;
    let amt_after = sched[DEATH + 1].0;
    assert!(amt_before > 0.0, "payout active the month BEFORE death");
    assert!(
        amt_at_death > 0.0,
        "GAPLESS: payout active IN the death month (J&S-100)"
    );
    assert!(
        amt_after > 0.0,
        "payout continues AFTER the tagged member's death"
    );

    // NominalSpia + π̄=0 ⇒ flat real amount; the survivor's amount equals the
    // pre-death amount (same year index → continued geometric, no reset).
    assert!(
        (amt_at_death - amt_before).abs() < 1e-6 && (amt_after - amt_before).abs() < 1e-6,
        "survivor's payout must equal the pre-death amount (continued geometric): \
         before={amt_before}, at_death={amt_at_death}, after={amt_after}"
    );

    // Tagging: before the death the stream is tagged member0; from the death
    // month onward it is tagged member1 (the survivor re-registration).
    assert!(
        sched[DEATH - 1].1.contains(&m0),
        "pre-death payout tagged the original member0"
    );
    assert_eq!(
        sched[DEATH + 1].1.iter().copied().collect::<Vec<_>>(),
        vec![m1],
        "post-death payout tagged ONLY the survivor member1"
    );
    // No double-pay at the death month: exactly one tagged member (the survivor),
    // not both streams overlapping.
    assert_eq!(
        sched[DEATH].1.len(),
        1,
        "no overlap at the death month — exactly one (survivor) stream pays"
    );
    assert!(
        sched[DEATH].1.contains(&m1),
        "death-month payout is the survivor's"
    );

    // Continues to the horizon (member1 never dies here).
    assert!(
        sched[HORIZON - 1].0 > 0.0,
        "J&S payout runs to the horizon while member1 alive"
    );
    let _ = first_payout;
}

#[test]
fn js100_non_tagged_member_death_does_not_perturb_stream() {
    // Converse: the NON-tagged member (member1) dies first; member0 (the tagged
    // member) is alive. The original member0-tagged stream is unaffected and NO
    // spurious survivor re-registration fires (the residual only re-registers
    // when the TAGGED member dies).
    const DEATH: usize = 60;
    let (log, hh, m0, m1) = household_log_two_member();
    let sched = run_two_member_js100(hh, m0, m1, m1, DEATH, &log);

    // The payout is unaffected across member1's death — same amount, still
    // tagged member0, no gap, no second (re-registered) stream.
    let amt_before = sched[DEATH - 1].0;
    let amt_at = sched[DEATH].0;
    let amt_after = sched[DEATH + 1].0;
    assert!(
        amt_before > 0.0 && amt_at > 0.0 && amt_after > 0.0,
        "payout active across the non-tagged death"
    );
    assert!(
        (amt_at - amt_before).abs() < 1e-6 && (amt_after - amt_before).abs() < 1e-6,
        "non-tagged death must NOT change the payout amount: \
         before={amt_before}, at={amt_at}, after={amt_after}"
    );
    // Still tagged member0 throughout — no re-registration to member1.
    assert!(
        sched[DEATH + 1].1.contains(&m0),
        "stream stays tagged member0"
    );
    assert!(
        !sched[DEATH + 1].1.contains(&m1),
        "no spurious re-registration to the non-tagged member1"
    );
    assert_eq!(
        sched[DEATH + 1].1.len(),
        1,
        "exactly one stream — no spurious duplicate"
    );
}

// ============================================================================
// (6) YAARI (1965) full-annuitization replication   [SPIKE — spike/yaari-replication]
//
// Yaari, "Uncertain Lifetime, Life Insurance, and the Theory of the Consumer"
// (RES 32(2), 1965), Case C: a consumer with NO bequest motive facing FAIR
// annuities, in a world whose ONLY uncertainty is lifetime (a single
// DETERMINISTIC interest-bearing asset, no equity premium), should hold 100% of
// wealth in actuarial notes. We replicate that result inside the engine by
// reconstructing each of Yaari's assumptions:
//
//   - Fair pricing:       λ = 0            (`fair_annuity` — Yaari's r(t)=j(t)+π_t)
//   - Single det. asset:  `single_rate_market(r)` sets stock = bond = real_rate
//                         = r, inflation = 0, so the portfolio earns a
//                         deterministic r AND the annuity prices at the SAME r
//                         (ADR 0061 §2) — the fair annuity = bond + mortality
//                         credit, i.e. it strictly dominates the bond.
//   - No bequest:         utility is the CONSUMPTION integral ONLY; terminal
//                         wealth earns nothing, so the bond arm's leftover estate
//                         at an early death is wasted — exactly Yaari Case C.
//   - Random lifetime:    E[U] integrates realized consumption over the mortality
//                         distribution, using the SAME StatCan×CIA table that
//                         prices the annuity (internal consistency = Yaari's
//                         "known probability distribution").
//
// Efficiency: the consumer can't see the (exogenous) death, so its consumption
// path is identical regardless of WHEN death lands. So we run each fraction ONCE
// over the full horizon and compute E[U] = Σ_k P(die at k)·U_k by truncating that
// single consumption path at k — deterministic, no Monte Carlo noise.
// ============================================================================

const YAARI_GAMMA: f64 = 3.0; // CRRA risk aversion (γ > 1)
const YAARI_RATE: f64 = 0.04; // the single deterministic asset rate

/// Yaari's frictionless single deterministic asset: stock = bond = `annual` (so
/// any allocation earns `annual`), real_rate = `annual`, inflation = 0. The
/// portfolio compounds at a deterministic `annual`, and `AnnuityPolicy::price`
/// reads `r_nom = real_rate + annualize(0) = annual` at t* (ADR 0061 §2) — so
/// the annuity is priced at the SAME rate the bondholder earns. That alignment
/// is what makes the fair (λ=0) annuity = bond + mortality credit.
fn single_rate_market(annual: f64) -> BlockBootstrapSampler {
    let monthly = (1.0 + annual).powf(1.0 / 12.0) - 1.0;
    block1_sampler(
        flat_series(monthly, monthly, annual, 0.0),
        ts(START.0, START.1),
        "yaari-market",
    )
}

/// `annuity(...)` but FAIRLY priced (λ = 0) — Yaari's actuarially fair note,
/// where the expected return equals the market rate (no money's-worth load).
fn fair_annuity(member: MemberId, fraction: f64) -> AnnuityPolicy {
    let m = AnnuitantMember {
        id: member,
        sex: Sex::Male,
        dob: ymd(DOB),
        multiplier: 1.0,
    };
    AnnuityPolicy::new(
        vec![m],
        fraction,
        PURCHASE_OFFSET,
        SpiaProduct::Nominal,
        0.0, // λ = 0 — FAIR (vs the production 0.06 in `annuity(...)`)
        YAARI_RATE,
        0.0,
        pricing_mortality_sampler(),
        ts(START.0, START.1),
        HORIZON as u32,
        domain::currency::CurrencyFacet::Usd,
        0.0, // floor_responsiveness_k (4bnu probe; inert)
    )
}

/// CRRA flow utility u(c) = c^(1-γ)/(1-γ), γ > 1 (so u < 0, rising toward 0 as
/// c grows). Delegates to the production `scoring::crra_utility` with the Yaari
/// γ, so the test and the scorer share ONE flow-utility definition. Floored at
/// c = $1 to keep the integral finite if a month funds ~0 (also satisfies
/// `crra_utility`'s x > 0 contract). For γ = 3 this is identical to the prior
/// inline `c^(1-γ)/(1-γ)`.
fn crra(c: f64) -> f64 {
    scoring::crra_utility(c.max(1.0), YAARI_GAMMA)
}

/// P(alive at month-offset k | alive at start) for the single annuitant, for
/// k = 0..=HORIZON, from the SAME mortality table that prices the annuity.
fn survival_curve() -> Vec<f64> {
    let sampler = pricing_mortality_sampler();
    let dob = ymd(DOB);
    let at = ts(START.0, START.1);
    // YearMonth at month-offset k from START (= 2026-01), computed arithmetically.
    let ym_at = |k: usize| -> cashflow::YearMonth {
        let total = (START.1 as i64 - 1) + k as i64;
        let y = START.0 as i64 + total / 12;
        let mo = (total % 12) + 1;
        cashflow::YearMonth::new(y as i32, mo as u32).unwrap()
    };
    (0..=HORIZON)
        .map(|k| sampler.conditional_survival(Sex::Male, dob, at, ym_at(k), 1.0))
        .collect()
}

/// Expected lifetime CONSUMPTION utility (NO bequest), integrating a single
/// consumption path over the mortality distribution:
///   E[U] = Σ_{k≥1} P(die in month k)·U_k + P(survive horizon)·U_horizon,
/// where U_k = Σ_{t<k} u(c_t) is the CRRA sum of consumption ENJOYED before
/// death at month k (β = 1, time_preference 0). Terminal wealth earns nothing —
/// the estate is worthless, which is what makes Yaari's Case C bind.
///
/// DELIBERATELY NOT the production ICU (`scoring`'s `mean_intertemporal_
/// consumption_utility`, ADR 0033). Do NOT "tidy" this into a call to that — it
/// is a faithful instantiation of Yaari (1965)'s EXACT welfare object, with the
/// production lifecycle machinery stripped out so the replication isn't
/// contaminated. The four intentional divergences:
///   1. Survival: analytic survival curve × ONE deterministic path (Yaari's
///      expectation), vs ICU's IMPLICIT survival via MC death-sampling +
///      cross-path mean (sampling noise, couples to the MC harness).
///   2. Discount: mortality-only (β = 1, no pure time preference), vs ICU's
///      β = 0.96 annual time discount.
///   3. Consumption: RAW withdrawals floored at a flat $1 (see `crra`), vs ICU's
///      essential-target-RELATIVE floor (`icu_floor · essential_target_t`) — a
///      lifecycle-modeling device absent from Yaari's setup.
///   4. γ = 3 here (a clean Yaari choice) vs ICU's CGM-canonical γ = 5.
///
/// Only the CRRA flow-utility FORM is shared (`crra` → `scoring::crra_utility`);
/// the INTEGRAL is intentionally separate — that is where Yaari's assumptions
/// live. Collapsing it into ICU would silently weaken "we replicated Yaari" to
/// "we ran ICU under fair pricing." See FINDINGS.md.
fn expected_consumption_utility(withdrawals: &[f64], survival: &[f64]) -> f64 {
    let n = withdrawals.len().min(survival.len() - 1);
    let mut cum = vec![0.0; n + 1]; // cum[j] = Σ_{t<j} u(c_t)
    for t in 0..n {
        cum[t + 1] = cum[t] + crra(withdrawals[t]);
    }
    let mut eu = 0.0;
    for k in 1..=n {
        let p_die = (survival[k - 1] - survival[k]).max(0.0);
        eu += p_die * cum[k];
    }
    eu += survival[n] * cum[n]; // survive the whole horizon
    eu
}

#[test]
fn yaari_full_annuitization_beats_bond_under_fair_pricing() {
    let (log, hh, m) = household_log();
    let seed = 7;
    let survival = survival_curve();

    // One long-life run per fraction (no forced death). The consumer can't see
    // the death, so this single consumption path serves every death-month branch.
    let fractions = [0.0, 0.25, 0.5, 0.75, 1.0];
    let mut eus = Vec::new();
    for &f in &fractions {
        let ann = if f == 0.0 {
            None
        } else {
            Some(fair_annuity(m, f))
        };
        let out = run_in_market(
            WithAnnuity::new(tpaw_base(), ann),
            &log,
            hh,
            m,
            None,
            seed,
            single_rate_market(YAARI_RATE),
        );
        let eu = expected_consumption_utility(&out.withdrawals, &survival);
        eus.push(eu);
    }

    let eu_bond = eus[0];
    let eu_full = eus[fractions.len() - 1];
    assert!(
        eu_full > eu_bond,
        "YAARI Case C: full annuitization (fraction=1.0) must yield higher \
         expected CONSUMPTION utility than no annuitization (fraction=0.0) under \
         fair pricing (λ=0) + no bequest. E[U]_full={eu_full}, E[U]_bond={eu_bond}"
    );
    // The fix's economic signature (Yaari 1965): under fair pricing + no bequest,
    // expected consumption utility rises MONOTONICALLY with the annuitized
    // fraction. The planner now sees the full lifetime stream (ADR 0064) and
    // amortizes it into flat-for-life consumption, so each increment of
    // mortality-credited income is consumed rather than piled up unanticipated.
    // Pre-fix (merrillfront-ia0j) E[U] FELL as annuitization rose — the back-
    // loaded-consumption bug — so monotonicity here is the spec, not just the
    // endpoints.
    for i in 1..eus.len() {
        assert!(
            eus[i] >= eus[i - 1],
            "E[U] must not fall as annuitization rises (fraction={:.2} gave \
             E[U]={}, below fraction={:.2}'s {}); the consumer must amortize the \
             lifetime annuity, not back-load consumption",
            fractions[i],
            eus[i],
            fractions[i - 1],
            eus[i - 1]
        );
    }
}

// ---- O1: annuity real income is t0-anchored (offset-invariant), ADR 0064 ----
// Buy the SAME nominal SPIA at two purchase offsets (t*=0 vs t*=60) on a market
// with steady positive inflation, and compare realized REAL annuity income PER
// NOMINAL DOLLAR over the SHARED calendar window where both arms pay.
//
// Two confounds are deliberately controlled so the comparison isolates the
// deflation ANCHOR (and nothing else):
//   1. Calendar window — a nominal annuity's real value erodes with inflation,
//      so a later-starting arm's full-span total is legitimately smaller. We
//      compare only the overlap [LATE_OFFSET+1, PAYOUT], where both arms pay and
//      (offset is a multiple of 12, so) their per-year deflation anniversaries
//      coincide.
//   2. Nominal payout c — the premium is a fraction of the portfolio balance AT
//      PURCHASE, which differs at t*=0 vs t*=60, so c differs across arms. We
//      divide each arm's windowed real income by its own nominal c (from the
//      registration), comparing real income per nominal dollar.
//
// Under t0-anchoring the per-nominal-dollar real value is `1 / price_level(m)`
// for both arms ⇒ ratio ≈ 1.0. Under the OLD purchase anchor the late arm's was
// `price_level(t*) / price_level(m)`, inflating it by `price_level(60) ≈ 1.02^5
// ≈ 1.10` ⇒ ratio ≈ 1.10. So this test was RED before the t0-anchor unification
// (drop `p_at_purchase`), GREEN after.
#[test]
fn o1_annuity_income_is_t0_anchored_offset_invariant() {
    let (log, hh, m) = household_log();
    let seed = 7;
    // 2%/yr inflation; real_rate held so r_nom matches across arms.
    let infl_monthly = 1.02_f64.powf(1.0 / 12.0) - 1.0;
    let mk = || market_with(0.04, infl_monthly);
    const PAYOUT: u32 = 240; // equal payout_months across both arms
    const LATE_OFFSET: u32 = 60; // a multiple of 12 ⇒ anniversaries coincide

    let early = run_in_market(
        WithAnnuity::new(
            tpaw_base(),
            Some(annuity_at(m, SpiaProduct::Nominal, FRACTION, 0, PAYOUT)),
        ),
        &log,
        hh,
        m,
        None,
        seed,
        mk(),
    );
    let late = run_in_market(
        WithAnnuity::new(
            tpaw_base(),
            Some(annuity_at(
                m,
                SpiaProduct::Nominal,
                FRACTION,
                LATE_OFFSET,
                PAYOUT + LATE_OFFSET,
            )),
        ),
        &log,
        hh,
        m,
        None,
        seed,
        mk(),
    );

    // Shared calendar window where BOTH arms pay: early pays ~[1, PAYOUT], late
    // pays ~[LATE_OFFSET+1, PAYOUT+LATE_OFFSET]; the overlap is [LATE_OFFSET+1, PAYOUT].
    let turns = monthly_turns(START, HORIZON);
    let w_lo = turns[(LATE_OFFSET + 1) as usize].date();
    let w_hi = turns[PAYOUT as usize].date();
    let early_real = annuity_income_in_window(
        &early.annuity_segments,
        w_lo,
        w_hi,
        &early.realized_price_level,
    );
    let late_real = annuity_income_in_window(
        &late.annuity_segments,
        w_lo,
        w_hi,
        &late.realized_price_level,
    );
    assert!(
        early.annuity_nominal_at_purchase > 0.0 && late.annuity_nominal_at_purchase > 0.0,
        "both arms must register an annuity with a positive nominal payout"
    );
    assert!(
        early_real > 0.0 && late_real > 0.0,
        "both arms must pay annuity income in the shared window"
    );
    // Real income PER NOMINAL DOLLAR (removes the premium-base c difference).
    let early_per_nominal = early_real / early.annuity_nominal_at_purchase;
    let late_per_nominal = late_real / late.annuity_nominal_at_purchase;
    let ratio = late_per_nominal / early_per_nominal;
    eprintln!(
        "[o1] real income per nominal $ over shared window: early(t*=0)={early_per_nominal:.2} \
         late(t*={LATE_OFFSET})={late_per_nominal:.2} ratio={ratio:.4} (t0-anchored ⇒ ≈1.0)"
    );
    assert!(
        (ratio - 1.0).abs() < 0.01,
        "annuity real income per nominal dollar must be t0-anchored (offset-\
         invariant); ratio={ratio} (was ≈1.10 under the dropped purchase anchor)"
    );
}

/// DETERMINISM REGRESSION: `annuity_from_params` must yield annuitants sorted by
/// `MemberId`. The household projection backs members with a `HashMap`, so
/// `all_member_ids()` iteration is hash-randomized PER PROCESS; without the sort,
/// `members[0]` — the J&S survivor-re-registration key — flips between otherwise
/// identical runs, making the tax-aware score non-deterministic (~0.7% on the
/// canonical two-adult household). Asserting the output is sorted is the only
/// in-process-checkable invariant (the randomness is fixed within one process).
#[test]
fn annuitants_are_sorted_by_member_id_for_determinism() {
    use strategy::annuity::build::{AnnuityParams, annuity_from_params};
    let (log, _hh, _m0, _m1) = household_log_two_member();
    let params = AnnuityParams {
        purchase_month_offset: 120.0,
        annuitization_fraction: 0.5,
        currency: cashflow::CurrencyFacet::Usd,
        floor_responsiveness_k: 0.0,
    };
    let policy = annuity_from_params(SpiaProduct::Nominal, params, &log)
        .expect("annuity builds")
        .expect("fraction > 0 yields a policy");
    let ids = policy.annuitant_member_ids();
    assert_eq!(ids.len(), 2, "two-member household → two annuitants");
    let mut sorted = ids.clone();
    sorted.sort();
    assert_eq!(
        ids, sorted,
        "annuitants must be sorted by MemberId for a deterministic members[0]"
    );
}

// ----------------------------------------------------------------------------
// (zk8k) A purchase requires a LIVING annuitant.
//
// Pre-zk8k, `AnnuityPolicy::act` had no aliveness check: a death wiping out
// every annuitant at/before t* (the last death AT t* is the sharp case) still
// paid the full premium, while the payout stream's
// `AnyMemberAlive(annuitants)` condition could never pay — wealth burned out
// of the estate for nothing, on exactly the terminal turn the scorer reads.
// ----------------------------------------------------------------------------

#[test]
fn dead_annuitant_at_t_star_never_annuitizes() {
    let (mut log, hh, member) = household_log();
    // The annuitant dies the month BEFORE t* (PURCHASE_OFFSET = 12).
    log.append(build_event(
        &HouseholdEvent::MemberDeceased {
            household: hh,
            member,
            wealth_at_death: Currency::<USD>::new(Decimal::ZERO),
        },
        EventId::new(),
        ts(START.0, 12), // 2026-12, the month before t* (2027-01)
        actor(),
    ))
    .unwrap();

    let policy = annuity(member, SpiaProduct::Nominal, FRACTION);
    let portfolio = PortfolioState::new(INITIAL_BALANCE, 0.6);
    let parts = ViewParts::empty(ts(START.0, START.1), HORIZON as u32).with_household_from(&log);
    let view = parts.view(&log, &portfolio);
    let state = policy.init_path(&view, 7);

    // t* (month 12, all annuitants dead): NOTHING is emitted — no funding
    // Sell, no payout registration. Pre-zk8k this emitted the full premium
    // trade with a never-payable stream.
    let at_t_star = policy.act(&view, &state, ts(START.0 + 1, START.1), 7);
    assert!(
        at_t_star.is_empty(),
        "dead annuitant at t* must not annuitize: {at_t_star:?}"
    );
    // One-shot consumed: later turns stay silent too.
    let later = policy.act(&view, &state, ts(START.0 + 1, START.1 + 1), 7);
    assert!(later.is_empty(), "no late purchase either: {later:?}");
}
