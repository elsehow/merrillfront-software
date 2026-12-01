//! Per-member tax-return assembly (axis A of the 9zk.71 settlement
//! unification).
//!
//! Both tax orchestrations — the DEBIT (`settlement_rewriter.rs`, drives
//! scored wealth) and the REPORT (`report::path_tax_totals`, drives JSON
//! output) — fold a path's `CashflowEvent`s (plus materialized
//! recurring/planned income, the 9zk.65 fix) into one joint (MFJ) US
//! [`TaxReturnProjection`] and one per-member CA projection. The REPORT side
//! built this inline (score.rs:783-877); this lifts that assembly here as the
//! single source of truth. The DEBIT side adopts it in step 4 (currently it
//! still uses the aggregate-sentinel shortcut).
//!
//! `TaxReturnProjection` buckets observed events by event-year, so folding the
//! whole log vs `iter_until(now)` yields the same extracted year-Y return: the
//! report folds the whole path and extracts each December year; the debit (in
//! step 4) folds its partial log up to `now`. Both call this same helper.
//!
//! Pure-functional: a log fold, no I/O, no clock, no mutation of inputs.

use domain::currency::{CAD, ExchangeRate, USD};
use domain::id::MemberId;
use domain::time::Date;
use events::EventLog;
use std::collections::{BTreeMap, BTreeSet};
use tax::annual::Jurisdiction;
use tax::projection::TaxReturnProjection;

/// One settlement year's assembled returns: the joint (MFJ) US projection plus
/// each CA filer's per-member projection. The pair both tax orchestrations
/// extract `return_for_year` from.
pub type PerMemberReturns = (
    TaxReturnProjection<USD>,
    BTreeMap<MemberId, TaxReturnProjection<CAD>>,
);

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

/// Build the per-member tax returns both orchestrations settle (axis A of the
/// 9zk.71 unification). Folds every `CashflowEvent` in `log` PLUS the
/// recurring/planned income materialized up to `horizon_end` into one joint
/// (MFJ) US projection and one per-member CA projection (`new_for_member`).
///
/// The filer set = distinct `member` on `IncomeObserved` events (the only
/// variant `observe` acts on for member attribution), unioned with
/// `bank_members` — so a member with a loss bank but no income on this path
/// still gets a (zero-income, no-op) CA return. The US (MFJ-joint) projection
/// observes every member's income; each per-member CA projection's
/// `new_for_member` filter drops events for other members.
///
/// Returns `(us_projection, ca_projection_per_member)`. The caller extracts
/// `return_for_year` for the year(s) it settles.
pub fn per_member_returns(
    log: &EventLog,
    horizon_end: Date,
    bank_members: impl IntoIterator<Item = MemberId>,
) -> (
    TaxReturnProjection<USD>,
    BTreeMap<MemberId, TaxReturnProjection<CAD>>,
) {
    // Default (no path FX threaded): the pinned CAD→USD rate, byte-identical to
    // the v2.0.0 numbers. The path-rate-aware report (`report::path_tax_totals`,
    // bead 2i73) calls [`per_member_returns_at_fx`] with the realized rate.
    per_member_returns_at_fx(log, horizon_end, bank_members, tax::fx::pinned_cad_usd())
}

/// Path-FX-aware [`per_member_returns`] (bead 2i73 / ADR 0054): identical
/// assembly, but constructs the US joint + per-member CA projections with the
/// path-realized `fx_cad_to_usd_rate` so the INCOME-ENTRY USD→CAD conversion
/// uses the SAME rate the treaty/FTC seam settles at — closing the two-rate
/// mistranslation (income entry pinned at 0.73 while the CA→USD settle leg used
/// the path rate). `rate` is CAD→USD (multiply), from
/// `tax::fx::cad_to_usd_rate_from_level(level)`. Passing `tax::fx::pinned_cad_usd()`
/// reproduces [`per_member_returns`] exactly (the no-FX-leg byte-identity case).
/// Both projections convert only when the incoming CurrencyFacet differs
/// from the return's native currency, including CAD salary entering the US return.
pub fn per_member_returns_at_fx(
    log: &EventLog,
    horizon_end: Date,
    bank_members: impl IntoIterator<Item = MemberId>,
    fx_cad_to_usd_rate: ExchangeRate<CAD, USD>,
) -> (
    TaxReturnProjection<USD>,
    BTreeMap<MemberId, TaxReturnProjection<CAD>>,
) {
    // Decode the path's cashflow events once. Non-cashflow envelopes
    // (account/trade/household/etc.) don't decode to a `CashflowEvent` and are
    // intentionally skipped — only cashflow events feed the tax return.
    let events: Vec<cashflow::event::CashflowEvent> = log
        .iter()
        .filter_map(|env| cashflow::codec::decode(env).ok())
        .collect();

    // Materialize ordinary income for the tax layer (merrillfront-9zk.60).
    // Salary/SE income lives in the log as `RecurringIncomeStarted` +
    // `IncomePlanned` streams; `TaxReturnProjection::observe` only acts on
    // `IncomeObserved`. Expand those streams into per-period `IncomeObserved`
    // (reusing the same proration/growth core as `schedule_from_log` so wealth
    // and tax can never disagree). The materializer EXCLUDES realized gains
    // (already in `events` as `IncomeObserved`), so there is no double-count.
    // These events are LOCAL to the tax layer — never appended to the runner's
    // path log.
    let materialized =
        cashflow::projection::recurring_and_planned_income_observed(log, horizon_end);

    // Distinct CA filers = the distinct `member` on `IncomeObserved` events.
    // Every income event already carries the owning member, so this is the
    // exact filer set.
    let mut members: BTreeSet<MemberId> = BTreeSet::new();
    for ev in events.iter().chain(materialized.iter()) {
        members.extend(tax_members(ev));
    }
    // Seed members named only in the loss-bank config (defensive: a member
    // with a bank but no income this path still gets a zero-income CA return,
    // a no-op). Keeps the projection set ⊇ the bank set.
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
    // Observe BOTH the log's existing realized-gain `IncomeObserved` (in
    // `events`) AND the materialized ordinary-income `IncomeObserved` (in
    // `materialized`). Same observe loop: the per-member CA filter routes each
    // event to its owning member; the US (MFJ-joint) return takes all.
    for ev in events.iter().chain(materialized.iter()) {
        us_proj.observe(ev);
        for proj in ca_per_member.values_mut() {
            proj.observe(ev); // the per-member filter drops non-member events
        }
    }

    (us_proj, ca_per_member)
}

/// Year-scoped [`per_member_returns`]: builds the SAME `(US joint, per-member
/// CA)` projections, but folds only the events that land in tax `year` (with
/// recurring income materialized up to `horizon_end`). At each settlement the
/// caller extracts exactly `return_for_year(year)`, so folding the whole path
/// every year is wasted work that grows the run quadratically in horizon
/// (merrillfront-pjan). This is byte-identical to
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
    // the v2.0.0 numbers. The per-year-FX-aware report
    // (`report::path_tax_totals`, merrillfront-xdrz) calls
    // [`per_member_returns_for_year_at_fx`] with each year's settlement-turn rate.
    per_member_returns_for_year_at_fx(
        log,
        year,
        horizon_end,
        bank_members,
        tax::fx::pinned_cad_usd(),
    )
}

/// Path-FX-aware year-scoped [`per_member_returns_for_year`] (merrillfront-xdrz):
/// identical year-scoped assembly, but constructs the US joint + per-member CA
/// projections with `fx_cad_to_usd_rate` so the INCOME-ENTRY USD→CAD conversion
/// uses the rate the DEBIT read at THIS year's settlement turn — not the single
/// end-of-path rate the report formerly applied to every year. `rate` is
/// CAD→USD (multiply), from `tax::fx::cad_to_usd_rate_from_level(level)`; passing
/// `tax::fx::pinned_cad_usd()` reproduces [`per_member_returns_for_year`] exactly.
/// On a CONSTANT-FX path every year's rate equals the end-of-path rate, so this
/// is byte-identical to the whole-log assembly's `return_for_year(year)` (the
/// debit==report regime).
pub fn per_member_returns_for_year_at_fx(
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

    // Materialized recurring/planned income for `year` (the 9zk.65 fix),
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

/// Batch [`per_member_returns_for_year_at_fx`] across many settlement years with
/// ONE log decode + ONE recurring/planned-income materialization
/// (merrillfront-nwn7 perf). The per-year function re-decodes the WHOLE log
/// every year, so the report's per-year settlement loop
/// ([`crate::report::path_tax_totals`]) ran `O(horizon² · log)` on the
/// tax-aware scoring hot path. This decodes the path's realized `IncomeObserved`
/// once (bucketed by tax year), materializes recurring/planned income once for
/// the whole horizon (bucketed by tax year), then assembles each year's
/// `(US joint, per-member CA)` projection from its bucket at that year's
/// settlement-turn FX rate.
///
/// BYTE-IDENTICAL to calling
/// `per_member_returns_for_year_at_fx(log, year, horizon_end, banks, fx[year])`
/// for each year: the year-Y logged-income bucket is the same event set in the
/// same log order (the per-year version decode-then-filters in log order); the
/// whole-horizon materialization bucketed by year is the same per-year
/// subsequence the windowed `_for_year` materializer yields (the invariant
/// [`per_member_returns_for_year`] already documents); the filer set, per-year
/// FX rate, and `observe` fold are unchanged. A year absent from `fx_by_year`
/// falls back to the pinned rate (the no-FX-leg byte-identity case).
pub fn per_member_returns_by_year_at_fx(
    log: &EventLog,
    years: &[i32],
    horizon_end: Date,
    bank_members: &BTreeSet<MemberId>,
    fx_by_year: &BTreeMap<i32, ExchangeRate<CAD, USD>>,
) -> BTreeMap<i32, PerMemberReturns> {
    use cashflow::event::CashflowEvent;

    // ONE decode: bucket realized `IncomeObserved` by tax year (log order
    // preserved within a year — identical to the per-year decode-then-filter).
    let mut logged_by_year: BTreeMap<i32, Vec<CashflowEvent>> = BTreeMap::new();
    for ev in log
        .iter()
        .filter_map(|env| cashflow::codec::decode(env).ok())
    {
        let year = match &ev {
            CashflowEvent::IncomeObserved { at, .. } => at.year(),
            CashflowEvent::TaxYearOpening { as_of, .. } => as_of.year(),
            _ => continue,
        };
        logged_by_year.entry(year).or_default().push(ev);
    }

    // ONE materialization: recurring/planned income for the whole horizon,
    // bucketed by tax year (same per-year subsequence as the windowed
    // `_for_year` materializer — see [`per_member_returns_for_year`]).
    let mut materialized_by_year: BTreeMap<i32, Vec<CashflowEvent>> = BTreeMap::new();
    for ev in cashflow::projection::recurring_and_planned_income_observed(log, horizon_end) {
        if let CashflowEvent::IncomeObserved { at, .. } = &ev {
            materialized_by_year.entry(at.year()).or_default().push(ev);
        }
    }

    let empty: Vec<CashflowEvent> = Vec::new();
    years
        .iter()
        .map(|&year| {
            let fx = fx_by_year
                .get(&year)
                .copied()
                .unwrap_or_else(tax::fx::pinned_cad_usd);
            let logged = logged_by_year.get(&year).unwrap_or(&empty);
            let materialized = materialized_by_year.get(&year).unwrap_or(&empty);

            let mut members: BTreeSet<MemberId> = BTreeSet::new();
            for ev in logged.iter().chain(materialized.iter()) {
                members.extend(tax_members(ev));
            }
            members.extend(bank_members.iter().copied());

            let mut us_proj = TaxReturnProjection::<USD>::new(Jurisdiction::Us).with_fx_rate(fx);
            let mut ca_per_member: BTreeMap<MemberId, TaxReturnProjection<CAD>> = members
                .iter()
                .map(|m| {
                    (
                        *m,
                        TaxReturnProjection::<CAD>::new_for_member(Jurisdiction::Ca, *m)
                            .with_fx_rate(fx),
                    )
                })
                .collect();
            for ev in logged.iter().chain(materialized.iter()) {
                us_proj.observe(ev);
                for proj in ca_per_member.values_mut() {
                    proj.observe(ev);
                }
            }
            (year, (us_proj, ca_per_member))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use cashflow::event::CashflowEvent;
    use cashflow::facet::{CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet};
    use domain::currency::{Currency, USD};
    use domain::id::{EventId, MemberId};
    use domain::time::{Date, Timestamp};
    use events::{Actor, EventLog, SystemActor};
    use rust_decimal::Decimal;
    use tax::annual::TaxYear;

    fn actor() -> Actor {
        Actor::System(SystemActor::InitialPlanIngest)
    }

    fn ltcg_facets() -> FacetBag {
        FacetBag {
            category: CategoryFacet::Income,
            path_dependence: PathDependenceFacet::Independent,
            tax: TaxFacet::LTCG,
            social_insurance: cashflow::SocialInsuranceFacet::None,
            currency: cashflow::CurrencyFacet::Usd,
        }
    }

    fn income_observed(member: MemberId, amount: i64, year: i32, id: &str) -> CashflowEvent {
        CashflowEvent::IncomeObserved {
            id: id.into(),
            category: "capital_gain".into(),
            member,
            amount: Currency::<USD>::new(Decimal::new(amount, 0)),
            at: Date::from_ymd(year, 12, 1).unwrap(),
            facets: ltcg_facets(),
        }
    }

    fn append(log: &mut EventLog, ev: &CashflowEvent, year: i32) {
        let at = Timestamp::from_date(Date::from_ymd(year, 12, 1).unwrap());
        let env = cashflow::codec::encode(ev, EventId::new(), at, at, actor());
        log.append(env).unwrap();
    }

    fn horizon(year: i32) -> Date {
        Date::from_ymd(year, 12, 31).unwrap()
    }

    /// Two members, each with one `IncomeObserved` in 2030. The filer set has
    /// both → two CA projections keyed by member; the joint US projection
    /// observes both members' income (so its 2030 return reflects the SUM,
    /// while each CA return reflects only its own member).
    #[test]
    fn two_members_each_get_a_keyed_ca_return_us_is_joint() {
        let m0 = MemberId::from_path_local(0, 0);
        let m1 = MemberId::from_path_local(0, 1);
        let mut log = EventLog::in_memory();
        let ev0 = income_observed(m0, 200_000, 2030, "cg_m0");
        let ev1 = income_observed(m1, 100_000, 2030, "cg_m1");
        append(&mut log, &ev0, 2030);
        append(&mut log, &ev1, 2030);

        let (us_proj, ca_per_member) = per_member_returns(&log, horizon(2030), std::iter::empty());

        // Both members keyed.
        assert_eq!(ca_per_member.len(), 2);
        assert!(ca_per_member.contains_key(&m0));
        assert!(ca_per_member.contains_key(&m1));

        let y = TaxYear(2030);
        // US LTCG lands on Schedule D long-term, stored in USD as-is (no FX).
        let us_ltcg = "us_1040_sch_d_long_term";

        // Each per-member CA return sees only its own member's income, so each
        // member's CA return is non-empty (the per-member filter routed its own
        // event in) — the bank-only no-income case is covered separately below.
        // The CA amounts are FX-converted USD→CAD, so assert presence, not a
        // hardcoded dollar figure.
        assert!(!ca_per_member[&m0].return_for_year(y).line_items.is_empty());
        assert!(!ca_per_member[&m1].return_for_year(y).line_items.is_empty());

        // The joint US return sees the SUM of both members' income on one line.
        let us = us_proj.return_for_year(y);
        assert_eq!(
            us.line_items.get(us_ltcg).copied(),
            Some(Currency::<USD>::new(Decimal::new(300_000, 0)))
        );
    }

    /// A `bank_member` with no income on this path is still seeded as a
    /// (zero-income) CA return, keeping the projection set ⊇ the bank set.
    #[test]
    fn bank_member_with_no_income_is_seeded_zero_income() {
        let income_member = MemberId::from_path_local(0, 0);
        let bank_only_member = MemberId::from_path_local(0, 1);
        let mut log = EventLog::in_memory();
        let ev = income_observed(income_member, 200_000, 2030, "cg");
        append(&mut log, &ev, 2030);

        let (_us_proj, ca_per_member) =
            per_member_returns(&log, horizon(2030), std::iter::once(bank_only_member));

        // Both the income member and the bank-only member are keyed.
        assert_eq!(ca_per_member.len(), 2);
        assert!(ca_per_member.contains_key(&income_member));
        assert!(ca_per_member.contains_key(&bank_only_member));

        // The bank-only member's return is zero-income (a no-op): no income
        // was routed to it, so its line items are empty.
        let bank_ret = ca_per_member[&bank_only_member].return_for_year(TaxYear(2030));
        assert!(bank_ret.line_items.is_empty());
    }

    /// The pjan equivalence lock: for every settled year, the year-scoped
    /// `per_member_returns_for_year` must yield the SAME extracted US return
    /// and the SAME per-member CA returns as the whole-log `per_member_returns`
    /// followed by `return_for_year(year)`. Multi-year, multi-member, with a
    /// bank-only member — exactly the shape the rewriter folds.
    #[test]
    fn per_member_returns_for_year_matches_whole_log_extraction() {
        let m0 = MemberId::from_path_local(0, 0);
        let m1 = MemberId::from_path_local(0, 1);
        let bank_only = MemberId::from_path_local(0, 2);

        let mut log = EventLog::in_memory();
        // Income spread across years and members, so each year's slice is
        // distinct and the filer set changes year to year.
        append(&mut log, &income_observed(m0, 100_000, 2027, "a"), 2027);
        append(&mut log, &income_observed(m1, 50_000, 2027, "b"), 2027);
        append(&mut log, &income_observed(m0, 200_000, 2028, "c"), 2028);
        append(&mut log, &income_observed(m1, 75_000, 2029, "d"), 2029);

        let banks = || std::iter::once(bank_only);

        // Whole-log fold once; extract each year (the report path's shape).
        let (whole_us, whole_ca) = per_member_returns(&log, horizon(2029), banks());

        for year in [2027, 2028, 2029] {
            let ty = TaxYear(year);
            let (scoped_us, scoped_ca) =
                per_member_returns_for_year(&log, year, horizon(year), banks());

            // US (MFJ-joint) return identical for the year.
            assert_eq!(
                scoped_us.return_for_year(ty).line_items,
                whole_us.return_for_year(ty).line_items,
                "US year {year} diverged"
            );

            // Every CA member the whole-log fold produced a NON-EMPTY year-Y
            // return for must be present and identical in the scoped fold.
            // (Members with an empty year-Y return are no-ops; the scoped fold
            // is free to omit them — settling a $0 return adds $0 tax.)
            for (member, whole_proj) in &whole_ca {
                let whole_ret = whole_proj.return_for_year(ty);
                if whole_ret.line_items.is_empty() {
                    continue;
                }
                let scoped_proj = scoped_ca.get(member).unwrap_or_else(|| {
                    panic!("scoped fold missing CA member {member:?} in {year}")
                });
                assert_eq!(
                    scoped_proj.return_for_year(ty).line_items,
                    whole_ret.line_items,
                    "CA member {member:?} year {year} diverged"
                );
            }

            // The bank-only member is always seeded (⊇ bank set).
            assert!(scoped_ca.contains_key(&bank_only));
        }
    }
}
