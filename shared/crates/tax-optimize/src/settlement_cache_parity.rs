//! Whole-path parity lock for [`crate::settlement_cache::SettlementProjectionCache`]
//! (epic merrillfront-q49a, task q49a.4) — the front-loaded correctness
//! investment for the Option-A incremental settlement cache.
//!
//! The cache is the per-path, incremental form of the report's whole-log fold
//! ([`crate::per_member_returns`] / [`crate::per_member_returns_for_year`]). The
//! pjan test (`returns.rs`) locks the year-scoped fold against the whole-log
//! fold for ONE log; the cache adds a CURSOR that consumes only the
//! since-last-settlement envelopes and accumulates long-lived projections. This
//! module locks that incremental machine against the report's whole-log fold
//! ORACLE across randomized multi-year, multi-member event sequences replayed
//! turn-by-turn — and, critically, asserts not just the extracted returns but
//! the full [`crate::YearThreader`] settlement TOTAL (`us_paid` / `ca_paid` /
//! `total()`), which catches extra-zero-member or bank-threading divergence the
//! return-only check misses.
//!
//! ## Replay model (mirrors the production rewriter)
//! The rewriter only ever sees `view.log()` — the path log up to the current
//! turn `now`. We model a settlement at turn `T` as seeing the PARTIAL log:
//! every envelope appended on a turn `<= T`. The log is append-only and the
//! cache cursors over recorded (append) order, so the partial log at `T` is the
//! clone of the first-N envelopes recorded at-or-before `T`. `occurred_at` may
//! be back-dated (recorded later than it occurred); the partial-log membership
//! is by `recorded_at`, exactly as `view.log()` would contain it.
//!
//! At each settlement turn (chronological order) we mirror the rewriter's
//! derivation (`settlement_rewriter.rs`):
//!   * `year       = now.year()`
//!   * `horizon_end = now.date()` (death date on a mid-year terminal)
//!   * `terminal_member = Some(dying)` iff this is the last-death turn, else None
//!
//! then compute BOTH the cache returns
//! (`cache.settle_year(partial, year, horizon_end)`) and the oracle returns
//! (`per_member_returns(partial, horizon_end, banks)` then
//! `.return_for_year(year)` for US / per-member for CA — the REPORT whole-log
//! fold).
//!
//! ONE cache is threaded across the whole settlement sequence; TWO
//! [`YearThreader`]s are seeded identically at construction, one fed the cache
//! returns and one fed the oracle returns, and threaded across the WHOLE
//! sequence in order.
//!
//! ## Dual assertion, per settled year Y
//! 1. **Returns parity** (pjan pattern): `cache_us.line_items ==
//!    oracle_us.line_items`; every oracle CA member with a NON-EMPTY year-Y
//!    return is present in `cache_ca` with identical `line_items`; the bank
//!    members are present in `cache_ca`.
//! 2. **Threader-total parity**: feed `cache_ca` to the cache-threader and the
//!    oracle's equivalently-filtered CA set to the oracle-threader (the
//!    rewriter feeds the threader the cache's filtered `ca_returns`, so the
//!    cache-threader gets `cache_ca`; the oracle-threader gets the oracle's
//!    SAME non-empty∪bank filter — the faithful comparison). Assert the two
//!    [`YearSettlement`]s' `us_paid`, `ca_paid`, and `total()` are equal.
//!
//! ## Invariants this locks
//! 1. **member-set parity** — the cache's extract filter (non-empty-year-Y ∪
//!    bank) equals `per_member_returns_for_year`'s/`per_member_returns`'s set
//!    on the extracted year;
//! 2. **lazy member-creation equivalence** — a member first seen via a realized
//!    `IncomeObserved` and one first seen via a materialized recurring stream
//!    both yield the same CA return as the whole-log fold;
//! 3. **materialize-window-exactly-once** — recurring income is materialized
//!    once per year (no cross-year bleed, no double-count) even when a terminal
//!    settlement re-enters the same year as that year's December;
//! 4. **back-dating inert** — an envelope whose `occurred_at` is in an earlier
//!    year than the turn it is appended on lands in its own past-year bucket,
//!    which a later settlement never re-extracts, so the cache stays equal to
//!    the oracle re-fold of the same partial log;
//! 5. **terminal partial-year window correctness** — a last-death settlement
//!    landing mid-year (`horizon_end` = the death date, `terminal_member =
//!    Some(dying)`) settles the partial-year window identically through both
//!    paths.

use crate::YearThreader;
use crate::settlement_cache::SettlementProjectionCache;
use cashflow::SocialInsuranceFacet;
use cashflow::event::{CashflowEvent, Period, RecurringChange, StopReason};
use cashflow::facet::{CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet};
use domain::currency::{CAD, Currency, USD};
use domain::id::{EventId, HouseholdId, MemberId, RecurringId};
use domain::time::{Date, Timestamp};
use events::{Actor, EventEnvelope, EventLog, SystemActor};
use proptest::prelude::*;
use rust_decimal::Decimal;
use std::collections::{BTreeMap, BTreeSet};
use tax::annual::{AnnualReturn, TaxYear};
use tax::ca::CaLossCarryforward;
use tax::us::loss_carryover::UsCapitalLossCarryover;

// ---------------------------------------------------------------------------
// Builders
// ---------------------------------------------------------------------------

fn actor() -> Actor {
    Actor::System(SystemActor::InitialPlanIngest)
}

fn income_facets() -> FacetBag {
    FacetBag {
        category: CategoryFacet::Income,
        path_dependence: PathDependenceFacet::Independent,
        tax: TaxFacet::EmploymentSalary,
        social_insurance: SocialInsuranceFacet::None,
        currency: cashflow::CurrencyFacet::Usd,
    }
}

fn ltcg_facets() -> FacetBag {
    FacetBag {
        category: CategoryFacet::Income,
        path_dependence: PathDependenceFacet::Independent,
        tax: TaxFacet::LTCG,
        social_insurance: SocialInsuranceFacet::None,
        currency: cashflow::CurrencyFacet::Usd,
    }
}

fn member(i: u64) -> MemberId {
    MemberId::from_path_local(0, i)
}

use test_support::ts;

fn dec(year: i32) -> Timestamp {
    ts(year, 12)
}

/// One recorded log entry: the envelope plus the turn (recorded_at timestamp)
/// it is appended on. The partial log at a settlement turn `T` is every entry
/// with `recorded_at <= T` (insertion order preserved).
struct Recorded {
    recorded_at: Timestamp,
    env: EventEnvelope,
}

/// A cashflow event recorded at `recorded_at` (the turn it is appended on). The
/// envelope's `occurred_at` is taken from the event's own date field, so a
/// back-dated event (recorded later than it occurred) is expressed by passing a
/// `recorded_at` in a later year than the event's date.
fn rec_cashflow(ev: &CashflowEvent, occurred_at: Timestamp, recorded_at: Timestamp) -> Recorded {
    let env = cashflow::codec::encode(ev, EventId::new(), occurred_at, recorded_at, actor());
    Recorded { recorded_at, env }
}

fn rec_deceased(member: MemberId, at: Timestamp) -> Recorded {
    let ev = plan::HouseholdEvent::MemberDeceased {
        household: HouseholdId::new(),
        member,
        wealth_at_death: Currency::<USD>::new(Decimal::ZERO),
    };
    let env = plan::codec::household::encode(&ev, EventId::new(), at, at, actor());
    Recorded {
        recorded_at: at,
        env,
    }
}

fn income_observed(
    member: MemberId,
    amount: i64,
    year: i32,
    month: u32,
    id: &str,
) -> CashflowEvent {
    CashflowEvent::IncomeObserved {
        id: id.into(),
        category: "capital_gain".into(),
        member,
        amount: Currency::<USD>::new(Decimal::new(amount, 0)),
        at: Date::from_ymd(year, month, 1).unwrap(),
        facets: ltcg_facets(),
    }
}

fn income_planned(member: MemberId, amount: i64, year: i32, id: &str) -> CashflowEvent {
    CashflowEvent::IncomePlanned {
        id: id.into(),
        category: "bonus".into(),
        member,
        amount: Currency::<USD>::new(Decimal::new(amount, 0)),
        planned_for: Date::from_ymd(year, 6, 1).unwrap(),
        facets: income_facets(),
    }
}

fn recurring_started(
    id: RecurringId,
    member: MemberId,
    per_month: i64,
    start: (i32, u32),
    end: Option<(i32, u32)>,
) -> CashflowEvent {
    CashflowEvent::RecurringIncomeStarted {
        id,
        category: "salary".into(),
        member,
        amount_per_period: Currency::<USD>::new(Decimal::new(per_month, 0)),
        period: Period::Monthly,
        start: Date::from_ymd(start.0, start.1, 1).unwrap(),
        end: end.map(|(y, m)| Date::from_ymd(y, m, 1).unwrap()),
        facets: income_facets(),
    }
}

// ---------------------------------------------------------------------------
// Replay harness
// ---------------------------------------------------------------------------

/// Seed two `YearThreader`s identically. The banks are keyed per member with a
/// fresh (non-empty) carryforward so the threader actually threads state across
/// years (a $0 bank would be a degenerate no-op for the bank-threading check).
fn seed_threaders(
    bank_members: &BTreeSet<MemberId>,
    members: &BTreeSet<MemberId>,
) -> (YearThreader, YearThreader) {
    // Everyone the records name, each 60 at the end of 2026.
    let household = tax::engine::Household::born_on(
        &members.iter().copied().collect::<Vec<_>>(),
        domain::time::Date::from_ymd(1966, 1, 1).unwrap(),
    );
    let banks: BTreeMap<MemberId, CaLossCarryforward> = bank_members
        .iter()
        .map(|m| {
            (
                *m,
                CaLossCarryforward::new(Currency::<CAD>::new(Decimal::new(500_000, 0))),
            )
        })
        .collect();
    (
        YearThreader::new(banks.clone(), UsCapitalLossCarryover::zero())
            .with_household(household.clone()),
        YearThreader::new(banks, UsCapitalLossCarryover::zero()).with_household(household.clone()),
    )
}

/// The partial log at settlement turn `T`: every recorded entry with
/// `recorded_at <= T`, cloned into a fresh in-memory log in RECORDED-AT order
/// (mirroring `view.log()`, which the runner appends chronologically as turns
/// advance). `records` is pre-sorted by `recorded_at` in [`assert_parity`], so
/// this is a stable prefix: the cache's append-order cursor sees a consistent
/// growing prefix across settlements (an unsorted insertion order would shift
/// indices between turns and desync the cursor — a test-harness artifact, not a
/// production shape, since the runner only ever appends in turn order).
fn partial_log(records: &[Recorded], turn: Timestamp) -> EventLog {
    let mut log = EventLog::in_memory();
    for r in records {
        if r.recorded_at <= turn {
            log.append(r.env.clone()).unwrap();
        }
    }
    log
}

/// Build the oracle's CA return set using the SAME non-empty-year-Y ∪ bank
/// filter the cache's `settle_year` applies — so the oracle threader is fed the
/// same member set the cache threader gets (the faithful comparison: the
/// rewriter feeds the threader the cache's filtered `ca_returns`).
fn oracle_ca_filtered(
    oracle_ca_proj: &BTreeMap<MemberId, tax::projection::TaxReturnProjection<CAD>>,
    year: i32,
    bank_members: &BTreeSet<MemberId>,
) -> BTreeMap<MemberId, AnnualReturn<CAD>> {
    let ty = TaxYear(year);
    oracle_ca_proj
        .iter()
        .filter_map(|(m, p)| {
            let ret = p.return_for_year(ty);
            if !ret.line_items.is_empty() || bank_members.contains(m) {
                Some((*m, ret))
            } else {
                None
            }
        })
        .collect()
}

/// The core replay + dual assertion. `records` are appended in insertion order;
/// `settlements` are the (turn, terminal_member) settlement points in
/// chronological order (one cache, two identically-seeded threaders threaded
/// across the whole sequence). `bank_members` seeds the cache + both threaders.
fn assert_parity(
    records: &[Recorded],
    settlements: &[(Timestamp, Option<MemberId>)],
    bank_members: &BTreeSet<MemberId>,
) {
    // Sort by recorded_at (STABLE — preserves within-turn append order) so the
    // partial log is a consistent growing prefix as turns advance, exactly as
    // the runner appends `view.log()`. The cache cursors over append order, so
    // an unstable insertion order would desync it (a harness artifact).
    let mut records: Vec<&Recorded> = records.iter().collect();
    records.sort_by_key(|r| r.recorded_at);
    let records: Vec<Recorded> = records
        .into_iter()
        .map(|r| Recorded {
            recorded_at: r.recorded_at,
            env: r.env.clone(),
        })
        .collect();
    let records = &records[..];

    let mut cache = SettlementProjectionCache::new(bank_members.clone());
    let everyone = {
        let whole = partial_log(
            records,
            Timestamp::from_date(Date::from_ymd(2200, 1, 1).unwrap()),
        );
        let (_, ca) = crate::per_member_returns(
            &whole,
            Date::from_ymd(2200, 1, 1).unwrap(),
            bank_members.iter().copied(),
        );
        ca.keys()
            .copied()
            .chain(bank_members.iter().copied())
            .collect()
    };
    let (mut cache_thr, mut oracle_thr) = seed_threaders(bank_members, &everyone);

    for &(turn, terminal_member) in settlements {
        let log = partial_log(records, turn);
        let year = turn.year();
        let horizon_end = turn.date();

        // --- cache returns (incremental) ---
        let (cache_us, cache_ca) = cache.settle_year(&log, year, horizon_end);

        // --- oracle returns (whole-log fold = the report path) ---
        let (oracle_us_proj, oracle_ca_proj) =
            crate::per_member_returns(&log, horizon_end, bank_members.iter().copied());
        let ty = TaxYear(year);
        let oracle_us = oracle_us_proj.return_for_year(ty);

        // 1. Returns parity (pjan pattern). US line items identical.
        assert_eq!(
            cache_us.line_items, oracle_us.line_items,
            "US line_items diverged at turn {turn:?} (year {year})"
        );

        // Every oracle CA member with a NON-EMPTY year-Y return must be present
        // in the cache's set with identical line_items. (Members whose year-Y
        // return is empty are no-ops the cache filter may omit.)
        for (m, p) in &oracle_ca_proj {
            let oracle_ret = p.return_for_year(ty);
            if oracle_ret.line_items.is_empty() {
                continue;
            }
            let cache_ret = cache_ca.get(m).unwrap_or_else(|| {
                panic!("cache CA set missing non-empty member {m:?} at turn {turn:?} (year {year})")
            });
            assert_eq!(
                cache_ret.line_items, oracle_ret.line_items,
                "CA member {m:?} line_items diverged at turn {turn:?} (year {year})"
            );
        }

        // Bank members are always present in the cache's CA set (superset).
        for bm in bank_members {
            assert!(
                cache_ca.contains_key(bm),
                "bank member {bm:?} absent from cache CA set at turn {turn:?} (year {year})"
            );
        }

        // 2. Threader-total parity. Feed the cache's filtered CA set to the
        //    cache-threader and the oracle's SAME-filter CA set to the
        //    oracle-threader; both threaders are seeded identically and threaded
        //    across the whole sequence.
        let oracle_ca = oracle_ca_filtered(&oracle_ca_proj, year, bank_members);

        // Member-set parity (invariant 1): the cache's extract filter
        // (non-empty-year-Y ∪ bank) must produce EXACTLY the oracle's
        // same-filter set — not merely a superset. This gives the test teeth on
        // an "include all members" regression (extra zero-return members settle
        // to $0, so the threader-total check below is inert to them).
        let cache_keys: BTreeSet<MemberId> = cache_ca.keys().copied().collect();
        let oracle_keys: BTreeSet<MemberId> = oracle_ca.keys().copied().collect();
        assert_eq!(
            cache_keys, oracle_keys,
            "CA member set diverged at turn {turn:?} (year {year})"
        );

        let terminal_members: BTreeSet<MemberId> = terminal_member.into_iter().collect();
        let cache_settlement = cache_thr.settle(
            &cache_us,
            &cache_ca,
            terminal_members.clone(),
            tax::us::federal::FilingStatus::MarriedJoint,
        );
        let oracle_settlement = oracle_thr.settle(
            &oracle_us,
            &oracle_ca,
            terminal_members,
            tax::us::federal::FilingStatus::MarriedJoint,
        );

        match (cache_settlement, oracle_settlement) {
            (Ok(c), Ok(o)) => {
                assert_eq!(
                    c.us_paid, o.us_paid,
                    "us_paid diverged at turn {turn:?} (year {year})"
                );
                assert_eq!(
                    c.ca_paid, o.ca_paid,
                    "ca_paid diverged at turn {turn:?} (year {year})"
                );
                assert_eq!(
                    c.total(),
                    o.total(),
                    "settlement total diverged at turn {turn:?} (year {year})"
                );
            }
            (c, o) => panic!(
                "threader settle-vs-refusal divergence at turn {turn:?} (year {year}): \
                 cache={:?} oracle={:?}",
                c.map(|s| s.total()),
                o.map(|s| s.total())
            ),
        }
    }
}

// ---------------------------------------------------------------------------
// Property generators
// ---------------------------------------------------------------------------

/// A randomized realized-income event: (member-index, amount, year-offset,
/// month). Amounts are positive (a capital gain) so they produce non-empty
/// returns and exercise the loss-bank threading.
fn realized_income_strategy(
    base_year: i32,
    n_years: i32,
    n_members: u64,
) -> impl Strategy<Value = (MemberId, i64, i32, u32)> {
    (
        0..n_members,
        50_000i64..400_000i64,
        0..n_years,
        1u32..=12u32,
    )
        .prop_map(move |(mi, amt, yoff, month)| (member(mi), amt, base_year + yoff, month))
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 96, ..ProptestConfig::default() })]

    /// Randomized multi-year, multi-member REALIZED income across a span, with
    /// a bank-only member (superset invariant) and a couple of recurring
    /// streams. Every December of the span is a settlement turn; the cache is
    /// replayed turn-by-turn against the whole-log oracle, asserting BOTH
    /// returns parity and threader totals.
    #[test]
    fn cache_matches_oracle_across_randomized_realized_and_recurring(
        incomes in proptest::collection::vec(
            realized_income_strategy(2030, 5, 3), 0..14),
        // A recurring salary stream's per-month amount + its end-year offset
        // (None = unbounded to horizon). Member 0 owns it.
        recur_amt in 2_000i64..12_000i64,
        recur_end in proptest::option::of(0i32..5i32),
    ) {
        let base_year = 2030;
        let n_years = 5;
        let bank_only = member(9);
        let bank_members: BTreeSet<MemberId> = [bank_only].into_iter().collect();

        let mut records = Vec::new();
        // A recurring salary for member 0 starting at the span's first January.
        records.push(rec_cashflow(
            &recurring_started(
                RecurringId::new(),
                member(0),
                recur_amt,
                (base_year, 1),
                recur_end.map(|e| (base_year + e, 12)),
            ),
            ts(base_year, 1),
            ts(base_year, 1),
        ));
        // Realized incomes, each recorded on the 1st of its own month.
        for (i, (m, amt, year, month)) in incomes.iter().enumerate() {
            let occurred = ts(*year, *month);
            records.push(rec_cashflow(
                &income_observed(*m, *amt, *year, *month, &format!("cg{i}")),
                occurred,
                occurred,
            ));
        }

        // Settle every December of the span, chronological. No terminal here.
        let settlements: Vec<(Timestamp, Option<MemberId>)> = (0..n_years)
            .map(|y| (dec(base_year + y), None))
            .collect();

        assert_parity(&records, &settlements, &bank_members);
    }

    /// Randomized PLANNED one-shots (`planned_for` in past / current / future
    /// years relative to a settlement) interleaved with realized income, plus a
    /// terminal mid-year death of a randomly-chosen member. Exercises the
    /// IncomePlanned → materialized-IncomeObserved routing AND a terminal
    /// partial-year settlement with `terminal_member = Some(dying)`.
    #[test]
    fn cache_matches_oracle_with_planned_oneshots_and_terminal_death(
        planned in proptest::collection::vec(
            (0..3u64, 50_000i64..300_000i64, 0..5i32), 0..10),
        realized in proptest::collection::vec(
            realized_income_strategy(2030, 5, 3), 0..8),
        death_year_off in 1i32..5i32,
        death_month in 1u32..=11u32, // mid-year (not December)
        dying_idx in 0..3u64,
    ) {
        let base_year = 2030;
        let bank_members: BTreeSet<MemberId> = BTreeSet::new();
        let dying = member(dying_idx);
        let death_turn = ts(base_year + death_year_off, death_month);

        let mut records = Vec::new();
        for (i, (mi, amt, yoff)) in planned.iter().enumerate() {
            let ev = income_planned(member(*mi), *amt, base_year + *yoff, &format!("plan{i}"));
            // Recorded on the span's first turn (a planned event is known up
            // front); its planned_for date drives the tax year.
            records.push(rec_cashflow(&ev, ts(base_year, 1), ts(base_year, 1)));
        }
        for (i, (m, amt, year, month)) in realized.iter().enumerate() {
            // Skip realized income at/after the death turn for the dying member
            // (the runner wouldn't emit post-death income for them); keep others.
            let occurred = ts(*year, *month);
            if *m == dying && occurred >= death_turn {
                continue;
            }
            records.push(rec_cashflow(
                &income_observed(*m, *amt, *year, *month, &format!("cg{i}")),
                occurred,
                occurred,
            ));
        }
        records.push(rec_deceased(dying, death_turn));

        // Settlements: each December strictly BEFORE the death year, then the
        // terminal mid-year death turn (the last-death settlement). This models
        // a household that ends at the (single) death: December never fires for
        // the death year, the terminal turn settles it. Chronological order.
        let mut settlements: Vec<(Timestamp, Option<MemberId>)> = (0..death_year_off)
            .map(|y| (dec(base_year + y), None))
            .collect();
        settlements.push((death_turn, Some(dying)));

        assert_parity(&records, &settlements, &bank_members);
    }
}

// ---------------------------------------------------------------------------
// Explicit deterministic fixtures for the trickier single shapes
// ---------------------------------------------------------------------------

/// Back-dating inert: an event whose `occurred_at` is in an EARLIER year than
/// the turn it is appended on (recorded after a later year's settlement). The
/// past-year bucket is never re-extracted, so the cache stays equal to the
/// oracle re-fold of the same partial log at every settlement.
#[test]
fn fixture_back_dated_event_is_inert() {
    let bank_members = BTreeSet::new();
    let records = vec![
        // 2030 income, recorded in 2030.
        rec_cashflow(
            &income_observed(member(0), 100_000, 2030, 12, "a"),
            ts(2030, 12),
            ts(2030, 12),
        ),
        // 2032 income, recorded in 2032.
        rec_cashflow(
            &income_observed(member(0), 200_000, 2032, 12, "b"),
            ts(2032, 12),
            ts(2032, 12),
        ),
        // BACK-DATED: a 2031 income recorded in 2033 (after the 2031 & 2032
        // settlements). Its occurred_at (2031) is earlier than its recorded_at
        // (2033). It lands in the 2031 bucket, which 2033's settlement never
        // re-extracts; the only settlement that should reflect it is 2031 — but
        // since it's recorded in 2033, NO settlement at-or-before 2032 sees it,
        // and 2033's settlement (year 2033) extracts only 2033 income. The
        // oracle re-fold of the same partial log agrees at every turn.
        rec_cashflow(
            &income_observed(member(0), 999_999, 2031, 6, "backdated"),
            ts(2031, 6),
            ts(2033, 1),
        ),
    ];

    // Settle each December 2030..2033 (2033 sees the back-dated env in its
    // partial log, but year 2033's return ignores the 2031 bucket).
    let settlements: Vec<(Timestamp, Option<MemberId>)> = [2030, 2031, 2032, 2033]
        .into_iter()
        .map(|y| (dec(y), None))
        .collect();

    assert_parity(&records, &settlements, &bank_members);
}

/// A recurring stream started AFTER a member's death produces no flows
/// (start-after-death). Plus a normal stream that the death truncates
/// mid-flight. Both must agree with the whole-log oracle.
#[test]
fn fixture_recurring_stream_started_after_death() {
    let bank_members = BTreeSet::new();
    let m0 = member(0);
    let m1 = member(1);
    let records = vec![
        // m0 salary 2030-01 .. unbounded; m0 dies 2032-06 → stream truncated.
        rec_cashflow(
            &recurring_started(RecurringId::new(), m0, 5_000, (2030, 1), None),
            ts(2030, 1),
            ts(2030, 1),
        ),
        rec_deceased(m0, ts(2032, 6)),
        // m1 dies first (2031-03), then a stream starts for m1 in 2032 — a
        // start-after-OWN-death that must produce no flows.
        rec_deceased(m1, ts(2031, 3)),
        rec_cashflow(
            &recurring_started(RecurringId::new(), m1, 7_000, (2032, 1), None),
            ts(2032, 1),
            ts(2032, 1),
        ),
    ];

    // Settle each December 2030..2034.
    let settlements: Vec<(Timestamp, Option<MemberId>)> =
        (2030..=2034).map(|y| (dec(y), None)).collect();

    assert_parity(&records, &settlements, &bank_members);
}

/// Member first sighted via a MATERIALIZED recurring stream (vs first via a
/// realized `IncomeObserved`) — the lazy-member-creation equivalence. One
/// member appears only through a recurring salary; another only through a
/// realized gain. Both must key correctly in the cache, matching the oracle.
#[test]
fn fixture_materialized_first_sighting_vs_realized_first_sighting() {
    let bank_members = BTreeSet::new();
    let recur_member = member(0);
    let realized_member = member(1);
    let records = vec![
        rec_cashflow(
            &recurring_started(
                RecurringId::new(),
                recur_member,
                4_000,
                (2030, 1),
                Some((2031, 12)),
            ),
            ts(2030, 1),
            ts(2030, 1),
        ),
        rec_cashflow(
            &income_observed(realized_member, 150_000, 2031, 7, "cg"),
            ts(2031, 7),
            ts(2031, 7),
        ),
    ];

    let settlements: Vec<(Timestamp, Option<MemberId>)> =
        (2030..=2032).map(|y| (dec(y), None)).collect();

    assert_parity(&records, &settlements, &bank_members);
}

/// A `RecurringIncomeModified` + `RecurringIncomeStopped` mid-stream, with a
/// bank-only member present — exercises the recurring-lifecycle fold through
/// the cache against the oracle, plus the bank-member superset.
#[test]
fn fixture_recurring_modified_stopped_with_bank_member() {
    let m0 = member(0);
    let bank_only = member(5);
    let bank_members: BTreeSet<MemberId> = [bank_only].into_iter().collect();
    let stream = RecurringId::new();
    let records = vec![
        rec_cashflow(
            &recurring_started(stream, m0, 5_000, (2030, 1), None),
            ts(2030, 1),
            ts(2030, 1),
        ),
        // +20% bump partway through 2031.
        rec_cashflow(
            &CashflowEvent::RecurringIncomeModified {
                id: stream,
                change: RecurringChange::PercentIncrease(0.20),
                at: Date::from_ymd(2031, 7, 1).unwrap(),
            },
            ts(2031, 7),
            ts(2031, 7),
        ),
        // Stopped in 2032.
        rec_cashflow(
            &CashflowEvent::RecurringIncomeStopped {
                id: stream,
                at: Date::from_ymd(2032, 4, 1).unwrap(),
                reason: StopReason::UserDirected,
            },
            ts(2032, 4),
            ts(2032, 4),
        ),
    ];

    let settlements: Vec<(Timestamp, Option<MemberId>)> =
        (2030..=2033).map(|y| (dec(y), None)).collect();

    assert_parity(&records, &settlements, &bank_members);
}

/// A non-last (spousal-rollover) death in an earlier year, then a terminal
/// last-death mid-year settlement — the multi-death terminal shape. The earlier
/// death is NOT a terminal settlement (it settles only via its December, if
/// any); the LAST death is the terminal partial-year settlement.
#[test]
fn fixture_intermediate_then_terminal_death() {
    let bank_members = BTreeSet::new();
    let first = member(0);
    let last = member(1);
    let records = vec![
        rec_cashflow(
            &income_observed(first, 120_000, 2030, 3, "a"),
            ts(2030, 3),
            ts(2030, 3),
        ),
        rec_cashflow(
            &income_observed(last, 80_000, 2030, 5, "b"),
            ts(2030, 5),
            ts(2030, 5),
        ),
        // First (rollover) death 2031-09; last death 2033-08 (mid-year terminal).
        rec_deceased(first, ts(2031, 9)),
        rec_cashflow(
            &income_observed(last, 200_000, 2032, 11, "c"),
            ts(2032, 11),
            ts(2032, 11),
        ),
        rec_deceased(last, ts(2033, 8)),
    ];

    // Settlements: Decembers 2030, 2031, 2032 (household still has `last`),
    // then the terminal mid-year 2033 death turn.
    let mut settlements: Vec<(Timestamp, Option<MemberId>)> = [2030, 2031, 2032]
        .into_iter()
        .map(|y| (dec(y), None))
        .collect();
    settlements.push((ts(2033, 8), Some(last)));

    assert_parity(&records, &settlements, &bank_members);
}

/// A terminal death landing on a DECEMBER turn in the SAME year that December
/// would otherwise settle — the materialize-exactly-once guard. Here the death
/// is in December: a single December-terminal settlement must still materialize
/// the year's recurring income exactly once (no double-count) and agree with
/// the oracle.
#[test]
fn fixture_terminal_death_in_december_materialize_once() {
    let bank_members = BTreeSet::new();
    let m0 = member(0);
    let records = vec![
        rec_cashflow(
            &recurring_started(RecurringId::new(), m0, 6_000, (2030, 1), None),
            ts(2030, 1),
            ts(2030, 1),
        ),
        rec_deceased(m0, ts(2032, 12)),
    ];

    let mut settlements: Vec<(Timestamp, Option<MemberId>)> =
        [2030, 2031].into_iter().map(|y| (dec(y), None)).collect();
    // The 2032 death lands in December: terminal settlement at the December
    // turn. (Only ONE settlement for 2032 — the terminal one.)
    settlements.push((dec(2032), Some(m0)));

    assert_parity(&records, &settlements, &bank_members);
}
