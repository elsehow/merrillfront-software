//! `SequencerProjectionCache` — the per-path, incremental form of
//! [`crate::rewriter::year_to_date_returns`] (epic merrillfront-vlhy, task
//! vlhy.1).
//!
//! The tax-aware withdrawal sequencer's year-to-date read used to re-decode and
//! re-fold the WHOLE path-so-far log on EVERY `Action::Withdrawal` turn
//! (`year_to_date_returns` scans `view.log().iter_until(now)` each call). On a
//! ~700-turn monthly path that is O(Y) per turn and O(Y²) over the whole
//! horizon — profiling put it at ~86% of per-path CPU on the canonical
//! household. This cache replaces that with ONE incremental cursor advance: each
//! withdrawal consumes only the log envelopes appended since the previous turn,
//! folding them into two long-lived aggregate projections (one US, one CA).
//!
//! It is STRUCTURALLY simpler than the sibling
//! [`crate::settlement_cache::SettlementProjectionCache`] (q49a.2): there is no
//! recurring/planned-stream materialization, no `IncomePlanned`→`IncomeObserved`
//! conversion, no per-member CA decomposition, no loss bank, and no death
//! detection. The sequencer-facing read folds ONLY what is literally logged
//! (the realized position) into one AGGREGATE US projection
//! (`TaxReturnProjection::new(Jurisdiction::Us)`) and one AGGREGATE CA
//! projection (`::new(Jurisdiction::Ca)`), exactly mirroring the original loop's
//! `us.observe(&event); ca.observe(&event);` per decoded envelope.
//!
//! ## Correctness — why `skip(cursor)` is byte-identical to `iter_until(now)`
//! The original folds `iter_until(now)` (envelopes with `occurred_at <= now`)
//! and extracts `return_for_year(now.year())`. This cache's `advance` consumes
//! ALL newly-appended envelopes via `skip(cursor)` regardless of `occurred_at`.
//! The extracted current-year return agrees because:
//! - [`TaxReturnProjection::observe`] buckets each `IncomeObserved` by its
//!   `at.year()`, and [`TaxReturnProjection::return_for_year`] reads only that
//!   year's bucket.
//! - A future-dated envelope the original's `iter_until(now)` excludes is either
//!   (a) `IncomePlanned` / a non-income variant, which `observe` no-ops anyway,
//!   or (b) dated in a FUTURE year, so it buckets into a future-year slot that
//!   `return_for_year(now.year())` ignores (the merrillfront-4fo case). Either
//!   way the current-year extraction is unchanged.
//!
//! This is the same reasoning that makes q49a's settlement cache byte-identical.
//! The exhaustive replay parity test against `year_to_date_returns` is a
//! separate task (vlhy.2).
//!
//! Pure-functional flavor: the cache is plain accumulating state — no I/O, no
//! clock, no globals; it is constructed fresh per MC path by the
//! [`crate::SequencerRewriter`] so nothing leaks across paths.

use cashflow::codec;
use domain::currency::{CAD, USD};
use events::EventLog;
use tax::annual::{AnnualReturn, Jurisdiction, TaxYear};
use tax::projection::TaxReturnProjection;

/// Incremental per-path year-to-date projection state. Mirrors the AGGREGATE
/// `(US, CA)` assembly of [`crate::rewriter::year_to_date_returns`], but
/// accumulated across the path rather than re-folded on each withdrawal turn.
pub(crate) struct SequencerProjectionCache {
    /// Log index already consumed. The path log is append-only, so a plain
    /// index over `log.iter()` is a stable cursor.
    cursor: usize,
    /// The aggregate US projection — folds every member's income (MFJ-joint).
    us_proj: TaxReturnProjection<USD>,
    /// The aggregate CA projection — folds every member's income. The
    /// sequencer-facing read is a household-aggregate view (unlike the
    /// settlement path's per-member CA decomposition), matching the original
    /// `year_to_date_returns` which used a single `::new(Jurisdiction::Ca)`.
    ca_proj: TaxReturnProjection<CAD>,
}

impl SequencerProjectionCache {
    /// A fresh cache: empty cursor and two empty aggregate projections (one US,
    /// one CA), exactly the two `TaxReturnProjection::new(..)` the original
    /// `year_to_date_returns` allocated on every call.
    pub(crate) fn new() -> Self {
        Self {
            cursor: 0,
            us_proj: TaxReturnProjection::<USD>::new(Jurisdiction::Us),
            ca_proj: TaxReturnProjection::<CAD>::new(Jurisdiction::Ca),
        }
    }

    /// Advance the cursor over the newly-appended envelopes (append-only log →
    /// plain index), decoding each and observing it into BOTH the US and CA
    /// projections — exactly the per-envelope body of the original
    /// `year_to_date_returns` loop (`if let Ok(event) = codec::decode(env) {
    /// us.observe(&event); ca.observe(&event); }`).
    ///
    /// Idempotent: with the cursor already at `log.len()` there are no new
    /// envelopes, so a second call is a no-op (and the projections are
    /// unchanged). The rewriter calls this BEFORE [`Self::returns_for_year`].
    pub(crate) fn advance(&mut self, log: &EventLog) {
        for env in log.iter().skip(self.cursor) {
            if let Ok(event) = codec::decode(env) {
                self.us_proj.observe(&event);
                self.ca_proj.observe(&event);
            }
        }
        self.cursor = log.len();
    }

    /// Extract the year-to-date `(US, CA)` aggregate returns for tax `year`,
    /// reading only that year's bucket from each projection. Byte-identical to
    /// `(us.return_for_year(TaxYear(year)), ca.return_for_year(TaxYear(year)))`
    /// in the original `year_to_date_returns`, given the cache has been advanced
    /// to `log.len()`.
    pub(crate) fn returns_for_year(&self, year: i32) -> (AnnualReturn<USD>, AnnualReturn<CAD>) {
        let ty = TaxYear(year);
        (
            self.us_proj.return_for_year(ty),
            self.ca_proj.return_for_year(ty),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use cashflow::SocialInsuranceFacet;
    use cashflow::event::CashflowEvent;
    use cashflow::facet::{CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet};
    use domain::currency::{Currency, USD};
    use domain::id::{EventId, MemberId};
    use domain::time::{Date, Timestamp};
    use events::{Actor, EventLog, SystemActor};
    use rust_decimal::Decimal;

    fn actor() -> Actor {
        Actor::System(SystemActor::InitialPlanIngest)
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

    /// Append `ev` to `log` with `occurred_at = year/month/1`.
    fn append(log: &mut EventLog, ev: &CashflowEvent, year: i32, month: u32) {
        let at = Timestamp::from_date(Date::from_ymd(year, month, 1).unwrap());
        let env = codec::encode(ev, EventId::new(), at, at, actor());
        log.append(env).unwrap();
    }

    /// Reference whole-log aggregate fold, mirroring the body of
    /// `crate::rewriter::year_to_date_returns` (sans the `iter_until` cutoff —
    /// the tests below choose extraction years that make the cutoff irrelevant,
    /// which is exactly the equivalence this cache relies on).
    fn whole_log_fold(log: &EventLog, year: i32) -> (AnnualReturn<USD>, AnnualReturn<CAD>) {
        let ty = TaxYear(year);
        let mut us = TaxReturnProjection::<USD>::new(Jurisdiction::Us);
        let mut ca = TaxReturnProjection::<CAD>::new(Jurisdiction::Ca);
        for env in log.iter() {
            if let Ok(event) = codec::decode(env) {
                us.observe(&event);
                ca.observe(&event);
            }
        }
        (us.return_for_year(ty), ca.return_for_year(ty))
    }

    /// Realized `IncomeObserved` across two years extracts the right per-year
    /// US + CA aggregate returns (and matches a fresh whole-log fold).
    #[test]
    fn realized_income_across_two_years() {
        let m = MemberId::from_path_local(0, 0);
        let mut log = EventLog::in_memory();
        append(&mut log, &income_observed(m, 100_000, 2030, "a"), 2030, 12);
        append(&mut log, &income_observed(m, 200_000, 2031, "b"), 2031, 12);

        let mut cache = SequencerProjectionCache::new();
        cache.advance(&log);

        for year in [2030, 2031] {
            let (cache_us, cache_ca) = cache.returns_for_year(year);
            let (ref_us, ref_ca) = whole_log_fold(&log, year);
            assert_eq!(cache_us.line_items, ref_us.line_items, "US year {year}");
            assert_eq!(cache_ca.line_items, ref_ca.line_items, "CA year {year}");
            assert!(!cache_us.line_items.is_empty(), "US year {year} non-empty");
            assert!(!cache_ca.line_items.is_empty(), "CA year {year} non-empty");
        }
    }

    /// A FUTURE-year `IncomeObserved` appended early is ignored by
    /// `returns_for_year(current_year)` — it buckets into the future-year slot,
    /// so the current-year extraction matches the whole-log fold (which the
    /// original's `iter_until(now)` would have excluded entirely, but both agree
    /// on the current year). This is the merrillfront-4fo equivalence.
    #[test]
    fn future_year_income_ignored_for_current_year() {
        let m = MemberId::from_path_local(0, 0);
        let mut log = EventLog::in_memory();
        // Current-year income plus a future-dated (2040) planned-realization.
        append(
            &mut log,
            &income_observed(m, 100_000, 2030, "now"),
            2030,
            12,
        );
        append(
            &mut log,
            &income_observed(m, 999_000, 2040, "future"),
            2040,
            12,
        );

        let mut cache = SequencerProjectionCache::new();
        cache.advance(&log);

        let (cache_us, cache_ca) = cache.returns_for_year(2030);
        let (ref_us, ref_ca) = whole_log_fold(&log, 2030);
        assert_eq!(cache_us.line_items, ref_us.line_items, "US current year");
        assert_eq!(cache_ca.line_items, ref_ca.line_items, "CA current year");

        // The future-year amount is bucketed elsewhere: the 2030 US line equals
        // ONLY the 2030 income, not the sum with 2040.
        let us_2030 = cache_us
            .line_items
            .get("us_1040_sch_d_long_term")
            .expect("2030 US LTCG line populated")
            .amount();
        assert_eq!(
            us_2030,
            Decimal::new(100_000, 0),
            "current-year US line excludes the future-year amount"
        );
    }

    /// `advance` is idempotent: a second call with no newly-appended envelopes
    /// is a no-op (the cursor is already at `log.len()`), so the extracted
    /// returns are unchanged.
    #[test]
    fn advance_is_idempotent() {
        let m = MemberId::from_path_local(0, 0);
        let mut log = EventLog::in_memory();
        append(&mut log, &income_observed(m, 100_000, 2030, "a"), 2030, 12);

        let mut cache = SequencerProjectionCache::new();
        cache.advance(&log);
        let (us1, ca1) = cache.returns_for_year(2030);

        cache.advance(&log); // no new envelopes
        let (us2, ca2) = cache.returns_for_year(2030);

        assert_eq!(
            us1.line_items, us2.line_items,
            "US stable across re-advance"
        );
        assert_eq!(
            ca1.line_items, ca2.line_items,
            "CA stable across re-advance"
        );
    }
}
