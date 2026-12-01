//! Whole-path parity lock for
//! [`crate::sequencer_cache::SequencerProjectionCache`] (epic merrillfront-vlhy,
//! task vlhy.2) — the correctness investment for vlhy.1's incremental
//! year-to-date cache.
//!
//! The sequencer cache is the per-path, incremental form of the withdrawal
//! sequencer's whole-log fold ([`crate::rewriter::year_to_date_returns`]). The
//! production rewriter used to call `year_to_date_returns(view, now)` on EVERY
//! `Action::Withdrawal` turn — re-decoding and re-folding the whole path-so-far
//! log (O(Y²) over the horizon). vlhy.1 replaced that with ONE incremental
//! cursor (`advance` consumes only the since-last-turn envelopes), and RETAINED
//! `year_to_date_returns` as the behavioral spec/oracle.
//!
//! This module locks the incremental cache against that oracle's whole-log fold
//! across multi-year, multi-member event sequences replayed TURN-BY-TURN —
//! asserting the cache's `(us, ca)` `AnnualReturn` `line_items` equal the
//! oracle's at EVERY turn, not just at the end (where a cursor bug hides).
//!
//! It is STRUCTURALLY simpler than the sibling settlement-cache parity test
//! (q49a.4, `settlement_cache_parity.rs`): the sequencer cache has no
//! per-member CA decomposition, no loss bank, no `YearThreader`, and no
//! recurring/planned-stream materialization. The sequencer-facing read folds
//! ONLY what is literally logged into one AGGREGATE US and one AGGREGATE CA
//! projection. So the parity assertion is just: two `AnnualReturn`s (US
//! aggregate, CA aggregate) from the cache == two from the oracle, per turn.
//!
//! ## Replay model (mirrors the production rewriter)
//! The rewriter only ever sees `view.log()` — the path log up to the current
//! turn `now`. We model a withdrawal turn at timestamp `T` as seeing the
//! PARTIAL log: every envelope recorded on a turn `<= T`. The log is
//! append-only and the cache cursors over recorded (append) order, so the
//! partial log at `T` is the clone of the first-N envelopes recorded
//! at-or-before `T`. `occurred_at` may be back-dated/forward-dated (recorded on
//! a different turn than it occurred); partial-log membership is by
//! `recorded_at`, exactly as `view.log()` would contain it.
//!
//! ONE cache is threaded across the whole turn sequence: at each turn we call
//! `cache.advance(partial)` once (incremental), then `returns_for_year(year)`.
//! At each turn we ALSO build a FRESH oracle result by calling the
//! production-adjacent [`crate::rewriter::year_to_date_returns`] DIRECTLY over
//! the SAME partial log with that turn's `now` — there is no local copy of the
//! oracle, so there is no drift risk. We assert `cache_us.line_items ==
//! oracle_us.line_items` AND `cache_ca.line_items == oracle_ca.line_items` at
//! EVERY turn.

use crate::sequencer_cache::SequencerProjectionCache;
use cashflow::SocialInsuranceFacet;
use cashflow::codec;
use cashflow::event::{CashflowEvent, Period};
use cashflow::facet::{CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet};
use domain::currency::{Currency, USD};
use domain::id::{EventId, MemberId, RecurringId};
use domain::time::{Date, Timestamp};
use events::{Actor, EventEnvelope, EventLog, SystemActor};
use proptest::prelude::*;
use rust_decimal::Decimal;

// ---------------------------------------------------------------------------
// Builders (style adapted from sequencer_cache.rs's inline tests +
// settlement_cache_parity.rs's Recorded harness)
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

/// One recorded log entry: the envelope plus the turn (`recorded_at`) it is
/// appended on. The partial log at a turn `T` is every entry with
/// `recorded_at <= T` (insertion order preserved).
struct Recorded {
    recorded_at: Timestamp,
    env: EventEnvelope,
}

/// A cashflow event recorded at `recorded_at` (the turn it is appended on). The
/// envelope's `occurred_at` is independent: a forward-dated event (recorded
/// before it occurs) is expressed by passing a `recorded_at` earlier than
/// `occurred_at`.
fn rec_cashflow(ev: &CashflowEvent, occurred_at: Timestamp, recorded_at: Timestamp) -> Recorded {
    let env = codec::encode(ev, EventId::new(), occurred_at, recorded_at, actor());
    Recorded { recorded_at, env }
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

/// The partial log at turn `T`: every recorded entry with `recorded_at <= T`,
/// cloned into a fresh in-memory log in RECORDED-AT order (mirroring
/// `view.log()`, which the runner appends chronologically as turns advance).
/// `records` is pre-sorted by `recorded_at` in [`assert_parity`], so this is a
/// stable growing prefix: the cache's append-order cursor sees a consistent
/// growing prefix across turns (an unsorted insertion order would shift indices
/// between turns and desync the cursor — a test-harness artifact, not a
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

/// The core replay + parity assertion. `records` are appended in
/// `recorded_at` order; `turns` are the withdrawal-turn timestamps in
/// chronological order. ONE cache is advanced incrementally turn-by-turn; at
/// each turn a FRESH oracle fold over the same partial log is the comparison.
fn assert_parity(records: &[Recorded], turns: &[Timestamp]) {
    // Sort by recorded_at (STABLE — preserves within-turn append order) so the
    // partial log is a consistent growing prefix as turns advance, exactly as
    // the runner appends `view.log()`. The cache cursors over append order, so
    // an unstable order would desync it (a harness artifact, not production).
    let mut sorted: Vec<&Recorded> = records.iter().collect();
    sorted.sort_by_key(|r| r.recorded_at);
    let records: Vec<Recorded> = sorted
        .into_iter()
        .map(|r| Recorded {
            recorded_at: r.recorded_at,
            env: r.env.clone(),
        })
        .collect();

    // ONE cache threaded across the whole turn sequence (incremental).
    let mut cache = SequencerProjectionCache::new();

    for &turn in turns {
        let log = partial_log(&records, turn);
        let year = turn.year();

        // --- cache returns (incremental advance + read) ---
        cache.advance(&log);
        let (cache_us, cache_ca) = cache.returns_for_year(year);

        // --- oracle returns: the retained production-adjacent spec called
        // directly (no local copy → no drift) ---
        let (oracle_us, oracle_ca) = crate::rewriter::year_to_date_returns(&log, turn);

        assert_eq!(
            cache_us.line_items, oracle_us.line_items,
            "US line_items diverged at turn {turn:?} (year {year})"
        );
        assert_eq!(
            cache_ca.line_items, oracle_ca.line_items,
            "CA line_items diverged at turn {turn:?} (year {year})"
        );
    }
}

// ---------------------------------------------------------------------------
// Property generator — randomized multi-year, multi-member replay (case 1, 2,
// 7 in aggregate; the subtle shapes 3/4/5/6/8 are explicit fixtures below).
// ---------------------------------------------------------------------------

/// A randomized realized-income event: (member-index, amount, year-offset,
/// month). Amounts positive (a capital gain) so they produce non-empty US + CA
/// returns and exercise the USD→CAD CA path.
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

    /// Case 1 (incremental multi-turn replay) + case 2 (multi-year, multi-member
    /// realized accumulation) + case 7 (multiple incomes per year interleaved
    /// across turns). Randomized realized income across a span and across 3
    /// members; every December of the span is a withdrawal turn; the ONE cache
    /// is advanced turn-by-turn and compared to a fresh whole-log oracle at EACH
    /// turn (where a cursor bug would hide).
    #[test]
    fn cache_matches_oracle_across_randomized_realized(
        incomes in proptest::collection::vec(
            realized_income_strategy(2030, 5, 3), 0..16),
    ) {
        let base_year = 2030;
        let n_years = 5;

        let mut records = Vec::new();
        for (i, (m, amt, year, month)) in incomes.iter().enumerate() {
            // Recorded on the 1st of its own month (occurred == recorded).
            let occurred = ts(*year, *month);
            records.push(rec_cashflow(
                &income_observed(*m, *amt, *year, *month, &format!("cg{i}")),
                occurred,
                occurred,
            ));
        }

        // Settle/read every December of the span, chronological.
        let turns: Vec<Timestamp> = (0..n_years).map(|y| dec(base_year + y)).collect();
        assert_parity(&records, &turns);
    }

    /// Monthly-turn variant: turns on EVERY month (not just December) across the
    /// span, with realized income scattered through the year — the per-month
    /// cadence the production sequencer actually runs at, so the incremental
    /// cursor is advanced ~12×/year and the current-year bucket is read mid-year
    /// (partial accumulation), each compared to the oracle.
    #[test]
    fn cache_matches_oracle_monthly_turns(
        incomes in proptest::collection::vec(
            realized_income_strategy(2030, 3, 2), 0..12),
    ) {
        let base_year = 2030;

        let mut records = Vec::new();
        for (i, (m, amt, year, month)) in incomes.iter().enumerate() {
            let occurred = ts(*year, *month);
            records.push(rec_cashflow(
                &income_observed(*m, *amt, *year, *month, &format!("cg{i}")),
                occurred,
                occurred,
            ));
        }

        // A turn on every month of a 3-year span.
        let mut turns = Vec::new();
        for y in 0..3 {
            for mth in 1u32..=12 {
                turns.push(ts(base_year + y, mth));
            }
        }
        assert_parity(&records, &turns);
    }
}

// ---------------------------------------------------------------------------
// Explicit deterministic fixtures for the subtle single shapes
// ---------------------------------------------------------------------------

/// CASE 1 (incremental multi-turn replay) — explicit. Income in two
/// consecutive years; turns at each December. Equality must hold at EACH turn,
/// not just the last (a cursor that re-folds from scratch, or one off by one,
/// would surface here).
#[test]
fn fixture_incremental_multi_turn_replay() {
    let m = member(0);
    let records = vec![
        rec_cashflow(
            &income_observed(m, 100_000, 2030, 6, "a"),
            ts(2030, 6),
            ts(2030, 6),
        ),
        rec_cashflow(
            &income_observed(m, 250_000, 2031, 9, "b"),
            ts(2031, 9),
            ts(2031, 9),
        ),
    ];
    let turns = vec![dec(2030), dec(2031)];
    assert_parity(&records, &turns);
}

/// CASE 2 (multi-year, multi-member accumulation) — explicit. Two members'
/// realized gains across two years; the cache is aggregate (member-blind), so
/// confirm aggregation matches the oracle's likewise-aggregate fold.
#[test]
fn fixture_multi_member_multi_year_aggregation() {
    let m0 = member(0);
    let m1 = member(1);
    let records = vec![
        rec_cashflow(
            &income_observed(m0, 100_000, 2030, 3, "a"),
            ts(2030, 3),
            ts(2030, 3),
        ),
        rec_cashflow(
            &income_observed(m1, 150_000, 2030, 7, "b"),
            ts(2030, 7),
            ts(2030, 7),
        ),
        rec_cashflow(
            &income_observed(m0, 80_000, 2031, 4, "c"),
            ts(2031, 4),
            ts(2031, 4),
        ),
        rec_cashflow(
            &income_observed(m1, 220_000, 2031, 11, "d"),
            ts(2031, 11),
            ts(2031, 11),
        ),
    ];
    let turns = vec![dec(2030), dec(2031)];
    assert_parity(&records, &turns);
}

/// CASE 3 (future-YEAR `IncomeObserved`, recorded before `now` reaches it). The
/// 2040 gain is recorded in 2030 (`recorded_at` 2030 → in the partial log from
/// the first turn). The oracle's `iter_until(now)` EXCLUDES it while `now` is in
/// 2030 (occurred_at 2040 > now). The cache OBSERVES it (folds all appended
/// envelopes) but buckets it into the 2040 slot, so `returns_for_year(2030)`
/// ignores it → both agree at the 2030 turn. At the 2040 turn (now >= the
/// event) BOTH then include it identically.
#[test]
fn fixture_future_year_income_recorded_early() {
    let m = member(0);
    let records = vec![
        rec_cashflow(
            &income_observed(m, 100_000, 2030, 6, "now"),
            ts(2030, 6),
            ts(2030, 6),
        ),
        // Forward-dated: occurs 2040, but recorded on the 2030 turn — present in
        // the partial log from 2030 onward.
        rec_cashflow(
            &income_observed(m, 999_000, 2040, 6, "future"),
            ts(2040, 6),
            ts(2030, 6),
        ),
    ];
    // 2030 turn: oracle excludes (iter_until), cache buckets to 2040 → agree.
    // 2040 turn: both include the future gain → agree.
    let turns = vec![dec(2030), dec(2040)];
    assert_parity(&records, &turns);

    // Belt-and-suspenders: assert the 2030 read literally excludes the 2040
    // amount (catches a cache that mis-bucketed into the current year).
    let log_2030 = partial_log(&records, dec(2030));
    let mut cache = SequencerProjectionCache::new();
    cache.advance(&log_2030);
    let (us_2030, _) = cache.returns_for_year(2030);
    let line = us_2030
        .line_items
        .get("us_1040_sch_d_long_term")
        .expect("2030 US LTCG line populated")
        .amount();
    assert_eq!(
        line,
        Decimal::new(100_000, 0),
        "current-year read must exclude the future-year amount"
    );
}

/// CASE 4 (genuine 4fo shape) — real future-dated `IncomePlanned` +
/// `RecurringIncomeStarted` STREAM DESCRIPTORS in the prior log (NOT a fake
/// future-year `IncomeObserved`). `observe` no-ops every non-`IncomeObserved`
/// variant, so both the cache and the oracle ignore these stream descriptors
/// entirely; only the realized `IncomeObserved` moves the returns. Both paths
/// must agree at every turn.
#[test]
fn fixture_genuine_4fo_stream_descriptors() {
    let m0 = member(0);
    let m1 = member(1);
    let records = vec![
        // A real future-dated planned bonus (planned_for 2035) recorded up front.
        rec_cashflow(
            &income_planned(m0, 500_000, 2035, "plan"),
            ts(2030, 1),
            ts(2030, 1),
        ),
        // A recurring salary stream descriptor (future-spanning) recorded up
        // front — observe() no-ops it (it's not IncomeObserved).
        rec_cashflow(
            &recurring_started(RecurringId::new(), m1, 8_000, (2031, 1), Some((2036, 12))),
            ts(2030, 1),
            ts(2030, 1),
        ),
        // The ONLY thing that should move the returns: a realized 2031 gain.
        rec_cashflow(
            &income_observed(m0, 120_000, 2031, 5, "cg"),
            ts(2031, 5),
            ts(2031, 5),
        ),
    ];
    let turns = vec![dec(2030), dec(2031), dec(2032)];
    assert_parity(&records, &turns);

    // The 2030 turn must be EMPTY (the only realized income is in 2031); the
    // stream descriptors contribute nothing.
    let log_2030 = partial_log(&records, dec(2030));
    let mut cache = SequencerProjectionCache::new();
    cache.advance(&log_2030);
    let (us_2030, ca_2030) = cache.returns_for_year(2030);
    assert!(
        us_2030.line_items.is_empty() && ca_2030.line_items.is_empty(),
        "stream descriptors must not populate any return line"
    );
}

/// CASE 5 (Dec→Jan year boundary). Turns straddle year-end: a December turn,
/// then the following January turn. The current-year bucket flips (Dec 2030
/// reads 2030's accumulation; Jan 2031 reads 2031's, which starts fresh) and
/// the prior year's bucket stays untouched (a later turn that re-reads 2030
/// gets the same value).
#[test]
fn fixture_dec_jan_year_boundary() {
    let m = member(0);
    let records = vec![
        rec_cashflow(
            &income_observed(m, 100_000, 2030, 11, "y30"),
            ts(2030, 11),
            ts(2030, 11),
        ),
        rec_cashflow(
            &income_observed(m, 70_000, 2031, 2, "y31"),
            ts(2031, 2),
            ts(2031, 2),
        ),
    ];
    // Dec 2030 (sees only y30), Jan 2031 (new-year bucket, y31 not yet),
    // Mar 2031 (sees y31). Each compared to the oracle.
    let turns = vec![ts(2030, 12), ts(2031, 1), ts(2031, 3)];
    assert_parity(&records, &turns);

    // The Jan-2031 turn's current-year (2031) return is empty (y31 occurs in
    // Feb, after the Jan turn), and crucially NOT the stale 2030 value.
    let log_jan = partial_log(&records, ts(2031, 1));
    let mut cache = SequencerProjectionCache::new();
    cache.advance(&log_jan);
    let (us_jan, _) = cache.returns_for_year(2031);
    assert!(
        us_jan.line_items.is_empty(),
        "new-year bucket must be empty, not the prior year's accumulation"
    );
}

/// CASE 6 (empty-income turns / empty-income year). A 2030 gain, then NO income
/// in 2031 at all. The 2031 turn's current-year return must be the EMPTY
/// `AnnualReturn`, not a stale carry-over of 2030's value.
#[test]
fn fixture_empty_income_year() {
    let m = member(0);
    let records = vec![rec_cashflow(
        &income_observed(m, 100_000, 2030, 6, "a"),
        ts(2030, 6),
        ts(2030, 6),
    )];
    // 2030 (has income), 2031 (empty), 2032 (empty) — all compared to oracle.
    let turns = vec![dec(2030), dec(2031), dec(2032)];
    assert_parity(&records, &turns);

    // The 2031 read is empty even though the cache holds 2030's accumulation.
    let log_2031 = partial_log(&records, dec(2031));
    let mut cache = SequencerProjectionCache::new();
    cache.advance(&log_2031);
    let (us_2031, ca_2031) = cache.returns_for_year(2031);
    assert!(
        us_2031.line_items.is_empty() && ca_2031.line_items.is_empty(),
        "empty year must return the empty AnnualReturn, not a stale prior-year value"
    );
}

/// CASE 7 (multiple incomes in the same year, interleaved across turns) —
/// explicit. Three gains in 2030 recorded on three different turns; the
/// mid-year reads see partial accumulation, the December read sees all three.
/// Each turn matches the oracle's same-prefix fold.
#[test]
fn fixture_same_year_interleaved_across_turns() {
    let m = member(0);
    let records = vec![
        rec_cashflow(
            &income_observed(m, 40_000, 2030, 2, "a"),
            ts(2030, 2),
            ts(2030, 2),
        ),
        rec_cashflow(
            &income_observed(m, 60_000, 2030, 5, "b"),
            ts(2030, 5),
            ts(2030, 5),
        ),
        rec_cashflow(
            &income_observed(m, 25_000, 2030, 9, "c"),
            ts(2030, 9),
            ts(2030, 9),
        ),
    ];
    // Turns after each: Mar (sees a), Jun (a+b), Oct (a+b+c), Dec (a+b+c).
    let turns = vec![ts(2030, 3), ts(2030, 6), ts(2030, 10), dec(2030)];
    assert_parity(&records, &turns);

    // Confirm the December read accumulated all three (125_000), so the test
    // genuinely exercises accumulation rather than last-write-wins.
    let log_dec = partial_log(&records, dec(2030));
    let mut cache = SequencerProjectionCache::new();
    cache.advance(&log_dec);
    let (us_dec, _) = cache.returns_for_year(2030);
    let line = us_dec
        .line_items
        .get("us_1040_sch_d_long_term")
        .expect("2030 US LTCG line populated")
        .amount();
    assert_eq!(
        line,
        Decimal::new(125_000, 0),
        "same-year incomes must accumulate, not overwrite"
    );
}

/// CASE 8 (CA FX path). The CA aggregate runs every USD `IncomeObserved` amount
/// through `usd_to_cad` (projection.rs ~line 87), so the CA return's line items
/// are NON-ZERO and NOT equal to the US line items. This fixture asserts the
/// cache's CA aggregate equals the oracle's CA aggregate AND that the CA value
/// is genuinely the FX-converted (non-USD) figure — so the CA path isn't only
/// tested at zero.
#[test]
fn fixture_ca_fx_conversion() {
    let m = member(0);
    let usd_amount = 100_000i64;
    let records = vec![rec_cashflow(
        &income_observed(m, usd_amount, 2030, 6, "a"),
        ts(2030, 6),
        ts(2030, 6),
    )];
    let turns = vec![dec(2030)];
    assert_parity(&records, &turns);

    // The CA line is the USD→CAD conversion of the gain; assert it equals the
    // projection's own fx::usd_to_cad and differs from the raw USD figure
    // (CAD > USD at any non-unity rate), so the CA aggregate is exercised at a
    // real FX value, not zero.
    let log = partial_log(&records, dec(2030));
    let mut cache = SequencerProjectionCache::new();
    cache.advance(&log);
    let (us, ca) = cache.returns_for_year(2030);

    let expected_cad =
        tax::fx::usd_to_cad(Currency::<USD>::new(Decimal::new(usd_amount, 0))).amount();
    // CA capital-gains line (ITA T1 line 12700), in CAD.
    let ca_line = ca
        .line_items
        .get("ca_t1_line_12700")
        .expect("CA capital-gains line populated")
        .amount();
    assert_eq!(
        ca_line, expected_cad,
        "CA aggregate must be the USD→CAD-converted gain"
    );
    let us_line = us
        .line_items
        .get("us_1040_sch_d_long_term")
        .expect("US LTCG line populated")
        .amount();
    assert_ne!(
        ca_line, us_line,
        "CA (CAD) line must differ from the US (USD) line — FX path exercised"
    );
}
