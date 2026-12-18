//! Per-member tax-return assembly (axis A of the settlement
//! unification).
//!
//! Tax settlement folds a path's
//! `CashflowEvent`s (plus materialized recurring/planned income, the
//! fix) into one joint (MFJ) US [`TaxReturnProjection`] and one per-member CA
//! projection; this is that assembly, the single source of truth.
//!
//! `TaxReturnProjection` buckets observed events by event-year, so folding the
//! whole log vs `iter_until(now)` yields the same extracted year-Y return.
//!
//! Pure-functional: a log fold, no I/O, no clock, no mutation of inputs.

use domain::currency::{CAD, ExchangeRate, USD};
use domain::id::MemberId;
use domain::time::Date;
use events::EventLog;
use std::collections::{BTreeMap, BTreeSet};
use tax::annual::Jurisdiction;
use tax::projection::TaxReturnProjection;

/// Members whose native return is affected by a tax-only opening ledger or
/// a regular income observation. Include payment-only members as filers.
pub(crate) fn tax_members(event: &cashflow::CashflowEvent) -> BTreeSet<MemberId> {
    match event {
        cashflow::CashflowEvent::IncomeObserved { member, .. } => BTreeSet::from([*member]),
        cashflow::CashflowEvent::TaxYearOpening {
            income,
            tax_paid_cad,
            ..
        } => income
            .iter()
            .map(|i| i.member)
            .chain(tax_paid_cad.keys().copied())
            .collect(),
        _ => BTreeSet::new(),
    }
}

/// Year-scoped [`per_member_returns`]: builds the SAME `(US joint, per-member
/// CA)` projections, but folds only the events that land in tax `year` (with
/// recurring income materialized up to `horizon_end`). At each settlement the
/// caller extracts exactly `return_for_year(year)`, so folding the whole path
/// every year is wasted work that grows the run quadratically in horizon.
/// This is byte-identical to
/// `per_member_returns(log, horizon_end, banks).0.return_for_year(year)` (and
/// likewise per CA member): `observe` buckets by `at.year()` and ignores every
/// non-`IncomeObserved` variant, so the only events that affect the year-Y
/// return are year-Y `IncomeObserved`; the filer set drops members with no
/// year-Y income (their year-Y CA return is an empty no-op), preserved exactly
/// for `bank_members`.
pub fn per_member_returns_for_year(
    log: &EventLog,
    year: i32,
    horizon_end: Date,
    bank_members: impl IntoIterator<Item = MemberId>,
) -> (
    TaxReturnProjection<USD>,
    BTreeMap<MemberId, TaxReturnProjection<CAD>>,
) {
    // Default (no path FX threaded): the pinned CAD→USD rate, byte-identical to
    // the v2.0.0 numbers. Per-year-FX-aware callers use
    // [`per_member_returns_for_year_at_fx`] with each year's settlement-turn rate.
    per_member_returns_for_year_at_fx(
        log,
        year,
        horizon_end,
        bank_members,
        tax::fx::pinned_cad_usd(),
    )
}

/// Path-FX-aware year-scoped [`per_member_returns_for_year`]:
/// identical year-scoped assembly, but constructs the US joint + per-member CA
/// projections with `fx_cad_to_usd_rate` so the INCOME-ENTRY USD→CAD conversion
/// uses the rate the DEBIT read at THIS year's settlement turn — not the single
/// end-of-path rate the report formerly applied to every year. `rate` is
/// CAD→USD (multiply), from `tax::fx::cad_to_usd_rate_from_level(level)`; passing
/// `tax::fx::pinned_cad_usd()` reproduces [`per_member_returns_for_year`] exactly.
/// On a CONSTANT-FX path every year's rate equals the end-of-path rate, so this
/// is byte-identical to the whole-log assembly's `return_for_year(year)` (the
/// debit==report regime).
pub(crate) fn per_member_returns_for_year_at_fx(
    log: &EventLog,
    year: i32,
    horizon_end: Date,
    bank_members: impl IntoIterator<Item = MemberId>,
    fx_cad_to_usd_rate: ExchangeRate<CAD, USD>,
) -> (
    TaxReturnProjection<USD>,
    BTreeMap<MemberId, TaxReturnProjection<CAD>>,
) {
    use cashflow::event::CashflowEvent;

    // Realized `IncomeObserved` whose tax year is `year` — the only logged
    // events `observe` acts on for this return (it buckets by `at.year()` and
    // no-ops every other variant). Decode-then-filter so the `at` used here is
    // the exact field `observe` buckets on.
    let events: Vec<CashflowEvent> = log
        .iter()
        .filter_map(|env| cashflow::codec::decode(env).ok())
        .filter(|ev| match ev {
            CashflowEvent::IncomeObserved { at, .. } => at.year() == year,
            CashflowEvent::TaxYearOpening { as_of, .. } => as_of.year() == year,
            _ => false,
        })
        .collect();

    // Materialized recurring/planned income for `year` (the fix),
    // windowed so we don't re-expand the whole path each settlement year.
    let materialized = cashflow::projection::recurring_and_planned_income_observed_for_year(
        log,
        year,
        horizon_end,
    );

    let mut members: BTreeSet<MemberId> = BTreeSet::new();
    for ev in events.iter().chain(materialized.iter()) {
        members.extend(tax_members(ev));
    }
    for member in bank_members {
        members.insert(member);
    }

    let mut us_proj =
        TaxReturnProjection::<USD>::new(Jurisdiction::Us).with_fx_rate(fx_cad_to_usd_rate);
    let mut ca_per_member: BTreeMap<MemberId, TaxReturnProjection<CAD>> = members
        .iter()
        .map(|m| {
            (
                *m,
                TaxReturnProjection::<CAD>::new_for_member(Jurisdiction::Ca, *m)
                    .with_fx_rate(fx_cad_to_usd_rate),
            )
        })
        .collect();
    for ev in events.iter().chain(materialized.iter()) {
        us_proj.observe(ev);
        for proj in ca_per_member.values_mut() {
            proj.observe(ev); // the per-member filter drops non-member events
        }
    }

    (us_proj, ca_per_member)
}
