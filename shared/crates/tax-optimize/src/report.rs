//! The REPORT-side settlement orchestration: re-fold a completed path's log
//! into per-jurisdiction returns and settle each December year to the dollars
//! the household pays (9zk.71). Pure log-in/numbers-out — the report twin of
//! the in-path DEBIT orchestration ([`crate::TaxSettlementRewriter`]); the two
//! share `YearThreader` / `per_member_returns_at_fx` / `last_death` so
//! reported future tax excludes opening payments, and includes future withholding (the debit==report invariant,
//! pinned by `tests/debit_report_equality.rs`).

use std::collections::{BTreeMap, BTreeSet};

use domain::currency::{CAD, Currency, ExchangeRate, USD};
use domain::id::MemberId;
use domain::time::Date;
use events::EventLog;
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use tax::annual::TaxYear;
use tax::ca::CaLossCarryforward;
use tax::projection::TaxReturnProjection;

/// Settle each December tax year, threading the CA loss carryforward
/// chronologically (matching `TaxSettlementRewriter`), and sum NET paid
/// dollars. This is the pure, testable kernel of the year-threading loop;
/// `path_tax_totals` delegates to it after folding the path log into
/// projections.
///
/// Returns `(us_paid, ca_paid, ftc)` as `Decimal` totals:
///
/// - `us_paid` — gross US tax (savings clause means the US side is not
///   reduced by the FTC).
/// - `ca_paid` — `(ca_tax - ftc).max(0)` — CA liability AFTER the treaty
///   foreign-tax credit.
/// - `ftc` — the credit Canada grants for US tax on the same income.
///
/// `initial_ca_loss_bank` is carried chronologically (ascending year order)
/// so the bank is exhausted across years exactly as `TaxSettlementRewriter`
/// exhausts it per path. `household` gives every member's date of birth; a
/// year with a member it does not name is refused, and the refusal returned:
/// a refused year is never a year without tax.
#[allow(clippy::too_many_arguments)]
pub fn settle_path_years(
    household: &crate::settle::Household,
    us_proj: &TaxReturnProjection<USD>,
    ca_per_member: &BTreeMap<MemberId, TaxReturnProjection<CAD>>,
    years: &[i32],
    initial_ca_loss_banks: BTreeMap<MemberId, CaLossCarryforward>,
    initial_us_carryover: tax::us::loss_carryover::UsCapitalLossCarryover,
    // Every (death-year, dying-member) on the path: each member settles their
    // death year under terminal rule B (ITA §111(2)), matching the in-path
    // `TaxSettlementRewriter` — not only the last death (merrillfront-4zc8).
    // Empty ⇒ no death in-horizon (every year settles normally). The caller
    // passes this because the pure kernel has no log to derive mortality from.
    deaths: &[(i32, MemberId)],
    // bead 1th / ADR 0054: the CAD→USD rate for the CA→USD treaty/FTC seam.
    // MUST match the rate the in-path `TaxSettlementRewriter` used (so the
    // REPORT path equals the DEBIT path). `tax::fx::pinned_cad_usd()` reproduces
    // the v2.0.0 numbers; the FX-aware caller passes the realized path rate.
    fx_cad_to_usd_rate: ExchangeRate<CAD, USD>,
) -> Result<(Decimal, Decimal, Decimal), crate::settle::SettleError> {
    // 9zk.71 (axis B): the per-member CA loss banks (ADR 0045 §3) and the US
    // §1212 capital-loss carryover (nqt) are threaded chronologically across
    // years by a `YearThreader` — the single source of truth both the report
    // (here) and the debit rewriter (step 4) share. Each member's bank
    // exhausts independently; absent members default to a zero bank inside
    // `settle_year`. A banked net LT loss shelters a later LT gain.
    let mut threader = crate::YearThreader::new(initial_ca_loss_banks, initial_us_carryover)
        .with_household(household.clone());
    let mut ordered = years.to_vec();
    ordered.sort_unstable();
    // `YearSettlement` fields are USD (ADR 0045 §2); accumulate in
    // `Currency<USD>` and convert to raw `Decimal` only at the return
    // boundary (the JSON-emit seam in `path_tax_totals`).
    let (mut us_total, mut ca_total, mut ftc_total) = (
        Currency::<USD>::zero(),
        Currency::<USD>::zero(),
        Currency::<USD>::zero(),
    );
    for &year in &ordered {
        let us_ret = us_proj.return_for_year(TaxYear(year));
        // One CA `AnnualReturn` per member for this year; `settle_year` sums
        // each member's CA tax (own brackets/BPA/bank) to the household total.
        let ca_returns: BTreeMap<MemberId, tax::annual::AnnualReturn<CAD>> = ca_per_member
            .iter()
            .map(|(member, proj)| (*member, proj.return_for_year(TaxYear(year))))
            .collect();
        // Every member who dies during `year` settles under terminal rule B
        // (ITA §111(2), merrillfront-4zc8); other members settle normally. The
        // threader threads the per-member CA banks + the US §1212 carryover
        // internally (nqt Task 5), matching `TaxSettlementRewriter`'s per-path
        // threading. On the (build-data-only) error path it returns `None` and
        // resets its banks to empty, so we skip this year's accumulation.
        let tm: BTreeSet<MemberId> = deaths
            .iter()
            .filter(|(ty, _)| *ty == year)
            .map(|(_, m)| *m)
            .collect();
        // `settle_path_years` is the pure projection-in kernel (no event log to
        // derive mortality state from); it settles MFJ, matching its v2.0.0
        // behavior. The survivor-phase filing-status derivation (ADR 0097) lives
        // in `path_tax_totals`, which has the log.
        // A refused year (a member without a date of birth) is not a year
        // without tax: it is the report's refusal.
        {
            let settlement = threader.settle_at_fx(
                &us_ret,
                &ca_returns,
                tm,
                tax::us::federal::FilingStatus::MarriedJoint,
                fx_cad_to_usd_rate,
            )?;
            us_total = us_total + settlement.us_paid - us_ret.opening_tax_paid;
            let prepaid_cad = ca_returns
                .values()
                .fold(Currency::<CAD>::zero(), |total, ret| {
                    total + ret.opening_tax_paid
                });
            ca_total = ca_total + settlement.ca_paid
                - tax::fx::cad_to_usd_at(prepaid_cad, fx_cad_to_usd_rate);
            ftc_total = ftc_total + settlement.ftc;
        }
    }
    Ok((us_total.amount(), ca_total.amount(), ftc_total.amount()))
}

/// Re-fold a completed path's `CashflowEvent`s into per-jurisdiction
/// `TaxReturnProjection`s, settle each `year` in `years`, and sum the
/// NET dollars the household actually pays to each government across years.
/// Returns `(us_paid, ca_paid, ftc)` in dollars (Decimal → f64):
///
/// - `us_paid` == `settlement.us_paid` (== gross US tax; the savings clause
///   means the US side is not reduced by the FTC).
/// - `ca_paid` == `settlement.ca_paid` == `(ca_tax - ftc).max(0)` — Canada's
///   liability AFTER the treaty foreign-tax credit.
/// - `ftc` == the credit Canada grants for US tax on the same income.
///
/// With an opening ledger, native opening payments are subtracted from the
/// respective totals. These are FUTURE tax cash outflows: future withholding
/// plus net settlement debit/refund. A refund can make a total negative.
/// Without an opening ledger, these are the full liabilities above.
///
/// `years` is the December-settled-years set (see caller): this mirrors
/// `TaxSettlementRewriter`'s December-boundary semantic so reported tax
/// equals paid tax exactly.
///
/// `initial_ca_loss_bank` is threaded chronologically (ascending year order)
/// across the December settlements — matching the rewriter's per-path
/// chronological threading so that reported tax equals paid tax exactly.
/// Pass `CaLossCarryforward::new(Decimal::ZERO)` for zero-bank (frictionless)
/// paths.
///
/// Public + standalone so it is unit-testable against a hand-built log
/// without standing up the full plan-loader / MC machinery.
///
/// A year the engine refuses, or a log whose household cannot be read, is
/// refused, and the refusal returned: never a year without tax.
pub fn path_tax_totals(
    log: &EventLog,
    years: &[i32],
    initial_ca_loss_banks: &BTreeMap<MemberId, CaLossCarryforward>,
    initial_us_carryover: tax::us::loss_carryover::UsCapitalLossCarryover,
) -> Result<(f64, f64, f64), crate::settle::SettleError> {
    path_tax_totals_observed(
        log,
        years,
        initial_ca_loss_banks,
        initial_us_carryover,
        |_, _, _, _, _| {},
    )
}

/// Observe the SAME annual settlements used by the aggregate report. Amounts
/// exclude opening prepayments and include future withholding; CAD tax is in
/// USD at the native settlement FX. Loss banks retain their native currencies.
pub fn path_tax_totals_observed(
    log: &EventLog,
    years: &[i32],
    initial_ca_loss_banks: &BTreeMap<MemberId, CaLossCarryforward>,
    initial_us_carryover: tax::us::loss_carryover::UsCapitalLossCarryover,
    mut observe: impl FnMut(i32, Currency<USD>, Currency<USD>, Currency<USD>, &crate::YearThreader),
) -> Result<(f64, f64, f64), crate::settle::SettleError> {
    // 9zk.66: detect the LAST death (terminal year + dying member) from the
    // log. A mid-year last death has no December turn, so its year is absent
    // from the December-only `years` set — yet the in-path rewriter settles it
    // (deemed disposition + rule B) at the death turn. Detect it, add its year
    // to the settled set, and settle it terminally, so reported == paid.
    //
    // 9zk.71: terminal-member detection is the shared `crate::last_death`
    // (axis C) — the same decode the debit rewriter uses. Map its
    // `(Timestamp, MemberId)` to the `(i32 year, MemberId)` shape this fn keys
    // years by.
    //
    // merrillfront-27h7: the last death is TERMINAL (rule B) only if it empties
    // the household — the SAME guard the debit rewriter applies
    // (`view.household().n_alive_members() == 0`, settlement_rewriter.rs). When
    // one member dies mid-horizon but the survivor outlives the horizon the
    // household is NOT empty, so that death year settles NORMALLY (not rule B),
    // matching the debit. `crate::household_empty` folds the log through
    // `HouseholdProjection` and checks no member is still alive. Gating
    // `last_death` here ⇒ `terminal`, `settlement_turn`, and `tm` all see the
    // survivor case as non-terminal. A survivor-outlives path would otherwise
    // make `report != debit`.
    let last_death = crate::last_death(log).filter(|_| crate::household_empty(log));
    let terminal: Option<(i32, MemberId)> = last_death.map(|(t, member)| (t.year(), member));

    let filing_history = crate::terminal::FilingHistory::from_log(log);
    let mut years_aug: Vec<i32> = years.to_vec();
    if let Some((ty, _)) = terminal {
        if !years_aug.contains(&ty) {
            years_aug.push(ty);
        }
    }
    years_aug.sort_unstable();
    years_aug.dedup();

    // `horizon_end` = Dec 31 of the last settled year (incl. the terminal year)
    // — the last year whose income the projection observes. The income
    // materializer truncates recurring streams at `MemberDeceased`, so a
    // terminal year only carries income earned up to the death.
    let horizon_end = years_aug
        .iter()
        .copied()
        .max()
        .and_then(|y| Date::from_ymd(y, 12, 31).ok())
        .unwrap_or_else(|| Date::from_ymd(1970, 1, 1).expect("epoch date is valid"));
    // merrillfront-xdrz: settle each year at the CAD→USD rate the DEBIT read AT
    // THAT YEAR'S SETTLEMENT TURN — not one end-of-path rate applied to every
    // year. The in-path `TaxSettlementRewriter` re-derives the rate each
    // settlement turn from `view.market().latest_return("SYNTH_CADUSD")` (the
    // market projection AS OF that turn). The report reproduces that by reading
    // `latest("SYNTH_CADUSD")` from a market projection cut off at the same
    // turn, via the SAME `crate::fx_rate_at` convention the debit uses — so the
    // year-2030 return is no longer converted at the year-2086 rate (the
    // report-≠-paid divergence this fixes). A regular year Y settles on the
    // FOLLOWING January turn (`settled_year`), so its rate is `latest` as of
    // Jan 1 of Y+1; the terminal (last-death) year settles at the death turn,
    // so its rate is `latest` as of the death timestamp.
    //
    // On a CONSTANT-FX path (the debit==report regime, and every existing
    // golden) every per-year rate equals the end-of-path rate, so this is
    // byte-identical to the prior single-rate path.
    let settlement_turn = |year: i32| -> domain::time::Timestamp {
        match terminal {
            // The terminal year settles at the exact death turn (rule B); read
            // the FX as of that timestamp, matching the debit.
            Some((ty, _)) if ty == year => last_death
                .map(|(t, _)| t)
                .expect("terminal year ⇒ a last-death timestamp exists"),
            // A regular year Y settles on the following January turn.
            _ => domain::time::Timestamp::from_date(
                Date::from_ymd(year + 1, 1, 1).expect("Jan 1 of Y+1 is a valid date"),
            ),
        }
    };

    // The CAD→USD rate as of `year`'s settlement turn: read the latest
    // `SYNTH_CADUSD` level from a market projection that includes only events at
    // or before that turn (`until` is inclusive), then map it via the shared
    // `crate::fx_rate_at` convention (`None` ⇒ pinned constant).
    let fx_rate_for_year = |year: i32| -> ExchangeRate<CAD, USD> {
        let until = settlement_turn(year);
        let projection = events::project(log, &market::MarketProjector, Some(until))
            .expect("MarketProjector::Error = Infallible; never fails");
        crate::fx_rate_at(&projection)
    };

    // Thread the per-member CA loss banks + US §1212 carryover chronologically
    // across the settlements (`YearThreader`), exactly as `settle_path_years`
    // does — but build EACH year's return assembly at its OWN settlement-turn
    // rate so the income-entry USD→CAD conversion also matches the debit's
    // per-turn rate (the cache's `set_fx_rate` per turn).
    let mut threader =
        crate::YearThreader::new(initial_ca_loss_banks.clone(), initial_us_carryover)
            .with_household(crate::household_from_log(log)?);
    let (mut us_total, mut ca_total, mut ftc_total) = (
        Currency::<USD>::zero(),
        Currency::<USD>::zero(),
        Currency::<USD>::zero(),
    );

    // merrillfront-nwn7 (perf): the per-year settlement loop below re-scanned the
    // whole log every year, making the report side of the tax-aware score
    // `O(horizon² · log)` — the dominant cost on the scoring hot path (re-profiled
    // 2026-06-23: ~75% of self-time was log re-decode + the allocation it churns,
    // `rust_decimal` only ~4%). Hoist the per-year full-log passes to single
    // passes, all byte-identical (same values, computed once instead of per year):
    //   1. each year's settlement-turn FX rate (was a market re-projection/year),
    //   2. the per-member return assembly (ONE decode + ONE materialization,
    //      bucketed by tax year — `per_member_returns_by_year_at_fx`),
    //   3. the terminal (dying) members per year (ONE `all_deaths` scan, replacing
    //      the per-year `terminal_members_in_year` introduced by merrillfront-4zc8).
    let bank_members: BTreeSet<MemberId> = initial_ca_loss_banks.keys().copied().collect();
    let fx_by_year: BTreeMap<i32, ExchangeRate<CAD, USD>> = years_aug
        .iter()
        .map(|&year| (year, fx_rate_for_year(year)))
        .collect();
    let returns_by_year = crate::per_member_returns_by_year_at_fx(
        log,
        &years_aug,
        horizon_end,
        &bank_members,
        &fx_by_year,
    );
    let deaths_by_year: BTreeMap<i32, BTreeSet<MemberId>> = {
        let mut m: BTreeMap<i32, BTreeSet<MemberId>> = BTreeMap::new();
        for (at, member) in crate::all_deaths(log) {
            m.entry(at.year()).or_default().insert(member);
        }
        m
    };

    for &year in &years_aug {
        let fx_rate = fx_by_year[&year];
        let (us_proj, ca_per_member) = &returns_by_year[&year];
        let us_ret = us_proj.return_for_year(tax::annual::TaxYear(year));
        let ca_returns: BTreeMap<MemberId, tax::annual::AnnualReturn<CAD>> = ca_per_member
            .iter()
            .map(|(member, proj)| (*member, proj.return_for_year(tax::annual::TaxYear(year))))
            .collect();
        // Rule B (ITA §111(2)) for EVERY member who dies during `year` — not
        // only the last death (merrillfront-4zc8). Derived from the SAME log via
        // the SAME `all_deaths` decode the debit rewriter uses, so report ==
        // debit on which members settle terminally. (`terminal`/`last_death`
        // above stay last-death-specific: they drive the death-turn FX timing and
        // the mid-year-last-death `years_aug` augmentation, which a non-last
        // rollover death — settled at the following-January boundary — does not
        // need.)
        let tm = deaths_by_year.get(&year).cloned().unwrap_or_default();
        let filing = filing_history.for_year(year, false);
        // A refused year (a member without a date of birth) is not a year
        // without tax: it is the report's refusal.
        {
            let settlement = threader.settle_at_fx(&us_ret, &ca_returns, tm, filing, fx_rate)?;
            us_total = us_total + settlement.us_paid - us_ret.opening_tax_paid;
            let prepaid_cad = ca_returns
                .values()
                .fold(Currency::<CAD>::zero(), |total, ret| {
                    total + ret.opening_tax_paid
                });
            ca_total = ca_total + settlement.ca_paid - tax::fx::cad_to_usd_at(prepaid_cad, fx_rate);
            ftc_total = ftc_total + settlement.ftc;
            observe(
                year,
                settlement.us_paid - us_ret.opening_tax_paid,
                settlement.ca_paid - tax::fx::cad_to_usd_at(prepaid_cad, fx_rate),
                settlement.ftc,
                &threader,
            );
        }
    }

    Ok((
        us_total.amount().to_f64().unwrap_or(0.0),
        ca_total.amount().to_f64().unwrap_or(0.0),
        ftc_total.amount().to_f64().unwrap_or(0.0),
    ))
}
