//! `CashflowState` — runner-maintained live state.
//!
//! Per Phase 2a design D6: `MCRunner::init_path` walks the prior log once
//! and projects into a `CashflowSchedule`. The v3.0.0 hazard samplers
//! (disability / unemployment / CPP-D / EI) emit IN-PATH cashflow events
//! mid-run, so `fold` is now REAL: it keeps the live schedule current with
//! every path-emitted envelope, exactly as `MarketState::fold` /
//! `HouseholdSnapshot::fold` keep their states current. The schedule a
//! consumer reads through `CashflowView` therefore reflects sampler-emitted
//! income changes (a stopped salary, a started EI / CPP-D stream), not just
//! the construction-time plan.
//!
//! **Implementation — incremental advance-style cursor (bec6).** `fold`
//! decodes the envelope ONCE into a [`DecodedScheduleEvent`] and advances a
//! long-lived [`RecurringStreamState`] cursor — the SAME fold
//! `schedule_from_decoded` replays from scratch, applied once per event
//! instead of once per event per rebuild (the O(events²)-per-path cost the
//! mjyq re-projection form carried). The schedule is then patched with the
//! event's delta:
//!
//! - **One-shot flows** (`*Observed` / `*Planned`) splice into their month at
//!   the one-shot boundary tracked in `oneshot_counts` — the cursor and every
//!   other month are untouched.
//! - **A FRESH `Recurring*Started`** only ADDS occurrences: the new stream's
//!   months are spliced in at the position `source_event`-sorted emission
//!   would have placed them. This is the high-volume in-path case (annuity
//!   payout-year segments, DI one-month benefit segments).
//! - **`Modified` / `Stopped` / `MemberDeceased` / a re-`Started`** (which
//!   REPLACES the prior stream — 1npe) can shrink or rewrite other months, so
//!   the recurring section is re-emitted from the cursor
//!   ([`RecurringStreamState::emit_windowed`]) and merged under the retained
//!   one-shot prefixes. No event re-fold, no re-decode — cost is bounded by
//!   active-streams × horizon-months, not by path length, and these events
//!   are the rare ones (hazard onsets/recoveries, ≤ 2 deaths).
//!
//! Equal by construction to `CashflowState::from_log` over the accumulated
//! log: the cursor fold is order-preserving and amount-path-independent (the
//! projection's module header), per-month flow order is `[one-shots in event
//! order] ++ [recurring occurrences sorted by source_event]` on both paths
//! (FP-addition order in `sum_by_mfn` — byte-identity), and the
//! prefix-split equivalence tests below lock schedule, nominal flag AND read
//! cache against the from-scratch projection.

use crate::event::CashflowEvent;
use crate::facet::PathDependenceFacet;
use crate::projection::{
    DecodedScheduleEvent, Occurrence, RecurringStreamState, ScheduleEventKind,
    decode_schedule_event, oneshot_flow, schedule_from_decoded,
};
use crate::schedule::{CashflowSchedule, RealizedCashflow, YearMonth};
use chrono::Datelike;
use domain::currency::CurrencyFacet;
use domain::time::Date;
use events::{EventEnvelope, EventLog};
use std::collections::BTreeMap;

const DEFAULT_HORIZON_YEARS: i32 = 100;

#[derive(Clone)]
pub struct CashflowState {
    /// The live schedule. Public for read access; patched incrementally (or,
    /// on stream-shrinking events, rebuilt) by [`Self::fold`]. Do NOT mutate
    /// it in place from outside the crate — the read cache below is keyed to
    /// it (the batched read `debug_assert`s the alignment).
    pub schedule: CashflowSchedule,
    /// The long-lived recurring-stream fold cursor (bec6): advanced once per
    /// folded event, exactly the fold `schedule_from_decoded` replays from
    /// scratch (order-preserving, so the chunking can't change the result).
    /// The recurring section of `schedule` is always
    /// `cursor.emit_windowed(None, None, horizon)`.
    cursor: RecurringStreamState,
    /// Per-month count of ONE-SHOT flows — always a prefix of that month's
    /// `schedule.by_month` vec, in event order, with recurring occurrences
    /// (sorted by `source_event`) after them. The splice boundary for both
    /// incremental insert paths, and the prefix retained across recurring
    /// rebuilds. Entries are only ever created with count ≥ 1.
    oneshot_counts: BTreeMap<YearMonth, usize>,
    /// Cached projection horizon — fixed once at construction so every
    /// emission inside `fold` uses the SAME horizon the initial
    /// `from_log` did (a drifting `chrono::Utc::now()` horizon across folds
    /// could shift the last unbounded-stream month between emissions).
    horizon: Date,
    /// MONOTONE: true once any flow carrying
    /// [`PathDependenceFacet::Nominal`](crate::facet::PathDependenceFacet) is
    /// visible — in the constructed schedule (`from_log`) or in a folded
    /// cashflow event. The runner's gate for the per-turn price-level series
    /// (nwn7): `Nominal` is the ONLY facet the deflation seam in
    /// `CashflowView::amount_in_usd_f64` reads `P(m)` for, so while this is
    /// false the series is provably unread and its O(horizon) per-turn
    /// construction is dead weight. May be true with no readable Nominal flow
    /// (e.g. one past the horizon) — that only builds an unread series, never
    /// skips a read one.
    has_nominal: bool,
    /// Per-flow classification + conversion cache for the batched triple
    /// read (mjyq part b) — rebuilt together with `schedule`, parallel to
    /// `schedule.by_month` (same months, same in-month flow order).
    read_cache: BTreeMap<YearMonth, Vec<ClassifiedFlow>>,
}

/// View-independent per-flow facts the batched read
/// (`CashflowView::income_essential_flex_by_mfn`) re-derived per turn:
/// the three accessor predicates, the `Nominal` deflation gate, and — for
/// USD-tagged flows — the `Decimal → f64` conversion, whose intrinsics
/// dominated the batched read loop on the kernel's per-turn suffix rebuild.
/// CAD-tagged flows cache `None`: their USD value depends on the view's
/// per-month FX rate, so they keep the bitwise-pinned per-read Decimal
/// conversion ([`CashflowView::amount_in_usd_f64`]'s CAD arm).
///
/// [`CashflowView::amount_in_usd_f64`]: crate::view::CashflowView
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) struct ClassifiedFlow {
    /// `net_income_at_mfn`'s predicate: an inflow that is not a
    /// future-savings reclassification.
    pub(crate) is_income: bool,
    /// `essential_per_month`'s predicate.
    pub(crate) is_essential: bool,
    /// `flex_per_month`'s predicate.
    pub(crate) is_flex: bool,
    /// `is_earned_income`'s predicate — the income subject to withholding
    /// (ADR 0079). Income reads net `earned × rate` from the gross sum.
    pub(crate) is_earned: bool,
    /// `PathDependenceFacet::Nominal` — the read applies the per-month
    /// price-level deflation after the (cached or live) FX step.
    pub(crate) is_nominal: bool,
    /// `Some(amount.to_f64())` for USD-tagged flows (computed once here —
    /// the identical pure conversion every read performed); `None` for CAD.
    pub(crate) usd_f64: Option<f64>,
}

fn classify(f: &RealizedCashflow) -> ClassifiedFlow {
    ClassifiedFlow {
        is_income: f.is_income_not_savings(),
        is_essential: f.is_essential(),
        is_flex: f.is_flex(),
        is_earned: f.is_earned_income(),
        is_nominal: f.facets.path_dependence == PathDependenceFacet::Nominal,
        usd_f64: match f.facets.currency {
            // The same expression as `amount_in_usd_f64`'s face-value arm —
            // pure, so caching it is bitwise-identical to recomputing it.
            CurrencyFacet::Usd => Some(f.amount.to_f64_lossy()),
            CurrencyFacet::Cad => None,
        },
    }
}

fn build_read_cache(schedule: &CashflowSchedule) -> BTreeMap<YearMonth, Vec<ClassifiedFlow>> {
    schedule
        .by_month
        .iter()
        .map(|(ym, flows)| (*ym, flows.iter().map(classify).collect()))
        .collect()
}

impl CashflowState {
    pub fn empty() -> Self {
        Self {
            schedule: CashflowSchedule::new(),
            cursor: RecurringStreamState::new(),
            oneshot_counts: BTreeMap::new(),
            horizon: default_horizon(),
            has_nominal: false,
            read_cache: BTreeMap::new(),
        }
    }

    pub fn from_log(log: &EventLog) -> Self {
        Self::build(log, default_horizon())
    }

    /// Retain the expansion horizon across a durable runner continuation; it
    /// must not move just because restoration happens on another calendar day.
    pub fn continuation_horizon(&self) -> Date {
        self.horizon
    }

    /// Rebuild derived schedules/cursors using the canonical event fold. The
    /// nominal-flow flag is monotone during execution, including stopped flows.
    pub fn restore_projection(
        log: &EventLog,
        horizon: Date,
        had_nominal_flows: bool,
    ) -> Result<Self, &'static str> {
        let mut state = Self::build(log, horizon);
        if state.has_nominal && !had_nominal_flows {
            return Err("cashflow checkpoint forgot nominal flows");
        }
        state.has_nominal = had_nominal_flows;
        Ok(state)
    }

    /// Test seam: construct with an explicit horizon so the prefix-split
    /// equivalence proptest doesn't expand every open-ended stream across
    /// the full 100-year default.
    #[cfg(test)]
    pub(crate) fn from_log_with_horizon(log: &EventLog, horizon: Date) -> Self {
        Self::build(log, horizon)
    }

    fn build(log: &EventLog, horizon: Date) -> Self {
        // Decode the construction log ONCE; the initial schedule is the same
        // from-scratch projection as always.
        let events: Vec<DecodedScheduleEvent> =
            log.iter().filter_map(decode_schedule_event).collect();
        let schedule = schedule_from_decoded(&events, horizon);
        // Seed the incremental cursor + one-shot bookkeeping from the SAME
        // decoded sequence the schedule was projected from, so `fold` can
        // advance from here instead of ever re-projecting.
        let mut cursor = RecurringStreamState::new();
        let mut oneshot_counts: BTreeMap<YearMonth, usize> = BTreeMap::new();
        for decoded in &events {
            cursor.advance_decoded(decoded);
            if let ScheduleEventKind::Cashflow(ev) = &decoded.kind {
                if let Some((ym, _)) = oneshot_flow(decoded.source_event, ev) {
                    *oneshot_counts.entry(ym).or_insert(0) += 1;
                }
            }
        }
        // One pass over the CONSTRUCTED schedule (not the log): exactly the
        // flows `CashflowView` can read. Folded events extend this monotonely.
        let has_nominal = schedule
            .by_month
            .values()
            .flatten()
            .any(|f| f.facets.path_dependence == crate::facet::PathDependenceFacet::Nominal);
        let read_cache = build_read_cache(&schedule);
        Self {
            schedule,
            cursor,
            oneshot_counts,
            horizon,
            has_nominal,
            read_cache,
        }
    }

    /// Has any [`PathDependenceFacet::Nominal`](crate::facet::PathDependenceFacet)
    /// flow been seen (schedule at construction, or any folded event)?
    /// Monotone — see the field doc. While false, the price-level deflation in
    /// `CashflowView::amount_in_usd_f64` is unreachable, so a consumer may
    /// skip supplying the per-month price-level series (nwn7).
    pub fn has_nominal_flows(&self) -> bool {
        self.has_nominal
    }

    /// The classified-flow cache entries for `ym`, index-aligned with
    /// `schedule.flows_at(ym)`. Consumed by the batched triple read.
    pub(crate) fn classified_at(&self, ym: YearMonth) -> &[ClassifiedFlow] {
        self.read_cache
            .get(&ym)
            .map(|v| v.as_slice())
            .unwrap_or(&[])
    }

    /// Apply a single path-emitted envelope, keeping the live schedule current.
    ///
    /// The envelope is decoded ONCE ([`decode_schedule_event`]); events the
    /// projection ignores — non-cashflow families, undecodable payloads, the
    /// `TaxPaid` / `DisabilityInsuranceConfigured` no-ops — cost exactly that
    /// decode attempt. A schedule-relevant event advances the long-lived
    /// cursor and patches the schedule with the event's delta (module header):
    /// one-shots and fresh `Started`s splice in; `Modified` / `Stopped` /
    /// `MemberDeceased` / re-`Started` re-emit the recurring section from the
    /// cursor under the retained one-shot prefixes.
    ///
    /// Correctness: every path yields exactly
    /// `schedule_from_decoded(accumulated decoded events, horizon)` — the same
    /// value [`Self::from_log`] computes for the accumulated log (whose
    /// per-event fold the cursor shares) — so the live state can never
    /// disagree with a from-scratch projection of the path so far. Locked by
    /// the prefix-split equivalence tests below.
    pub fn fold(&mut self, env: &EventEnvelope) {
        let Some(decoded) = decode_schedule_event(env) else {
            return;
        };
        match &decoded.kind {
            ScheduleEventKind::Cashflow(ev) => {
                self.has_nominal = self.has_nominal || event_has_nominal(ev);
                if let Some((ym, flow)) = oneshot_flow(decoded.source_event, ev) {
                    // One-shot: the cursor is untouched (one-shots are
                    // stream-fold no-ops); splice the flow into its month.
                    self.insert_oneshot(ym, flow);
                    return;
                }
                match ev {
                    CashflowEvent::TaxYearOpening { .. } => {
                        self.cursor.advance_decoded(&decoded);
                        self.rebuild_recurring();
                    }
                    CashflowEvent::RecurringIncomeStarted { id, .. }
                    | CashflowEvent::RecurringExpenseStarted { id, .. } => {
                        // A fresh Started only ADDS occurrences (any
                        // start-after-death truncation is already applied by
                        // the cursor before emission); a re-Started REPLACES
                        // the prior stream and must drop its flows.
                        let fresh = !self.cursor.has_stream(id);
                        self.cursor.advance_decoded(&decoded);
                        if fresh {
                            let occs = self.cursor.emit_stream_windowed(id, self.horizon);
                            self.insert_stream_occurrences(occs);
                        } else {
                            self.rebuild_recurring();
                        }
                    }
                    CashflowEvent::RecurringIncomeModified { id, .. }
                    | CashflowEvent::RecurringExpenseModified { id, .. }
                    | CashflowEvent::RecurringIncomeStopped { id, .. }
                    | CashflowEvent::RecurringExpenseStopped { id, .. } => {
                        // Modify/stop of an unknown stream is a fold no-op
                        // (skip-and-continue, as everywhere in the projector):
                        // nothing to re-emit.
                        let known = self.cursor.has_stream(id);
                        self.cursor.advance_decoded(&decoded);
                        if known {
                            self.rebuild_recurring();
                        }
                    }
                    // One-shots returned above; TaxPaid / DI-configured /
                    // housing-configured are filtered at decode. Nothing
                    // reaches here.
                    _ => {}
                }
            }
            ScheduleEventKind::MemberDeceased { .. } => {
                // May stop any number of streams whose aliveness condition
                // this death extinguishes; ≤ 2 per path, so just re-emit.
                self.cursor.advance_decoded(&decoded);
                self.rebuild_recurring();
            }
        }
    }

    /// Splice a one-shot flow into its month at the one-shot boundary: after
    /// the existing one-shots (this event's id is the largest, so event order
    /// is preserved), before the recurring occurrences — exactly where the
    /// from-scratch projection's first pass would have appended it.
    fn insert_oneshot(&mut self, ym: YearMonth, flow: RealizedCashflow) {
        let count = self.oneshot_counts.entry(ym).or_insert(0);
        let classified = classify(&flow);
        self.schedule
            .by_month
            .entry(ym)
            .or_default()
            .insert(*count, flow);
        self.read_cache
            .entry(ym)
            .or_default()
            .insert(*count, classified);
        *count += 1;
    }

    /// Splice one stream's occurrences into their months, each at the
    /// position the `source_event`-sorted emission would have placed it
    /// (binary search within the month's recurring section). Insert-only:
    /// correct exactly when no existing flow moves or disappears — i.e. for a
    /// FRESH `Started`.
    fn insert_stream_occurrences(&mut self, occs: Vec<Occurrence>) {
        for occ in occs {
            let (ym, flow) = occ.into_realized();
            let boundary = self.oneshot_counts.get(&ym).copied().unwrap_or(0);
            let flows = self.schedule.by_month.entry(ym).or_default();
            let pos = boundary
                + flows[boundary..].partition_point(|f| f.source_event < flow.source_event);
            let classified = classify(&flow);
            flows.insert(pos, flow);
            self.read_cache
                .entry(ym)
                .or_default()
                .insert(pos, classified);
        }
    }

    /// Re-emit the ENTIRE recurring section from the cursor and merge it
    /// under the retained per-month one-shot prefixes — the slow path for
    /// events that can shrink or rewrite already-emitted months. Months left
    /// with no flows drop out entirely (matching the from-scratch projection,
    /// which never creates empty entries).
    fn rebuild_recurring(&mut self) {
        let mut by_month: BTreeMap<YearMonth, Vec<RealizedCashflow>> = BTreeMap::new();
        for (ym, &count) in &self.oneshot_counts {
            let flows = self
                .schedule
                .by_month
                .get(ym)
                .expect("oneshot_counts only tracks months present in the schedule");
            by_month.insert(*ym, flows[..count].to_vec());
        }
        for occ in self.cursor.emit_windowed(None, None, self.horizon) {
            let (ym, flow) = occ.into_realized();
            by_month.entry(ym).or_default().push(flow);
        }
        self.schedule.by_month = by_month;
        self.read_cache = build_read_cache(&self.schedule);
    }
}

/// Does this event introduce a flow tagged
/// [`PathDependenceFacet::Nominal`](crate::facet::PathDependenceFacet)? The
/// monotone half of [`CashflowState::has_nominal_flows`] covering in-path
/// emissions (the annuity payout registration is today's only producer).
/// Modify/stop variants carry no `FacetBag` and can only alter or end an
/// already-seen stream, never re-tag one Nominal; `TaxPaid` /
/// `DisabilityInsuranceConfigured` / `HousingPurchaseConfigured` are projection
/// no-ops.
fn event_has_nominal(ev: &crate::event::CashflowEvent) -> bool {
    use crate::event::CashflowEvent as E;
    let facets = match ev {
        E::IncomeObserved { facets, .. }
        | E::ExpenseObserved { facets, .. }
        | E::IncomePlanned { facets, .. }
        | E::ExpensePlanned { facets, .. }
        | E::RecurringIncomeStarted { facets, .. }
        | E::RecurringExpenseStarted { facets, .. } => facets,
        E::RecurringIncomeModified { .. }
        | E::RecurringExpenseModified { .. }
        | E::RecurringIncomeStopped { .. }
        | E::RecurringExpenseStopped { .. }
        | E::DisabilityInsuranceConfigured { .. }
        | E::HousingPurchaseConfigured { .. }
        | E::TaxPaid { .. }
        | E::TaxRefunded { .. }
        | E::TaxYearOpening { .. } => return false,
    };
    facets.path_dependence == crate::facet::PathDependenceFacet::Nominal
}

fn default_horizon() -> Date {
    // 100 years from "now" is a generous default. Cashflow streams that
    // outlive the plan's horizon will be unfolded but read by no MFN
    // window. Cost is a memory bound on `by_month`; benefit is that the
    // projection doesn't need a plan-specific horizon parameter.
    let today = chrono::Utc::now().date_naive();
    Date::from_ymd(today.year() + DEFAULT_HORIZON_YEARS, 12, 31)
        .expect("year + 100 in valid range; Dec 31 always valid")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::codec::encode;
    use crate::event::CashflowEvent;
    use crate::facet::{CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet};
    use crate::schedule::YearMonth;
    use domain::currency::{Currency, USD};
    use domain::id::{EventId, MemberId};
    use domain::time::Timestamp;
    use events::{Actor, SamplerId, SystemActor};
    use rust_decimal::Decimal;

    fn actor() -> Actor {
        Actor::System(SystemActor::Sampler(SamplerId("test".into())))
    }

    #[test]
    fn empty_state_has_empty_schedule() {
        let s = CashflowState::empty();
        assert!(s.schedule.by_month.is_empty());
    }

    #[test]
    fn checkpoint_projection_retains_expansion_horizon_and_nominal_flag() {
        let horizon = Date::from_ymd(2040, 12, 31).unwrap();
        let mut log = EventLog::in_memory();
        let at = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let started = CashflowEvent::RecurringIncomeStarted {
            id: domain::id::RecurringId::new(),
            category: "salary".into(),
            member: MemberId::new(),
            amount_per_period: Currency::<USD>::from_f64(100.),
            period: crate::Period::Monthly,
            start: at.date(),
            end: None,
            facets: FacetBag {
                category: CategoryFacet::Income,
                path_dependence: PathDependenceFacet::Nominal,
                tax: TaxFacet::EmploymentSalary,
                social_insurance: Default::default(),
                currency: crate::CurrencyFacet::Usd,
            },
        };
        log.append(encode(&started, EventId::new(), at, at, actor()))
            .unwrap();
        let original = CashflowState::from_log_with_horizon(&log, horizon);
        let restored = CashflowState::restore_projection(
            &log,
            original.continuation_horizon(),
            original.has_nominal_flows(),
        )
        .unwrap();
        assert_eq!(restored.horizon, horizon);
        assert_eq!(restored.schedule, original.schedule);
        assert_eq!(restored.read_cache, original.read_cache);
        assert!(
            restored
                .schedule
                .flows_at(YearMonth::new(2041, 1).unwrap())
                .is_empty()
        );
        assert!(CashflowState::restore_projection(&log, horizon, false).is_err());
        // A previously encountered nominal flow can disappear from the live
        // schedule; the execution's monotone flag still survives restoration.
        assert!(
            CashflowState::restore_projection(&EventLog::in_memory(), horizon, true)
                .unwrap()
                .has_nominal_flows()
        );
    }

    #[test]
    fn from_log_projects() {
        let mut log = EventLog::in_memory();
        let d = Date::from_ymd(2026, 3, 1).unwrap();
        let t = Timestamp::from_date(d);
        let ev = CashflowEvent::IncomeObserved {
            id: "bonus".into(),
            category: "wages".into(),
            member: MemberId::new(),
            amount: Currency::<USD>::new(Decimal::new(1_000_000, 2)),
            at: d,
            facets: FacetBag {
                category: CategoryFacet::Income,
                path_dependence: PathDependenceFacet::Independent,
                tax: TaxFacet::EmploymentSalary,
                social_insurance: crate::facet::SocialInsuranceFacet::None,
                currency: crate::facet::CurrencyFacet::Usd,
            },
        };
        log.append(encode(&ev, EventId::new(), t, t, actor()))
            .unwrap();
        let s = CashflowState::from_log(&log);
        assert_eq!(
            s.schedule.flows_at(YearMonth::new(2026, 3).unwrap()).len(),
            1
        );
    }

    /// A non-cashflow envelope leaves the schedule untouched (and costs only
    /// the decode attempt): folding a payload that doesn't decode to a
    /// `CashflowEvent` and isn't `MemberDeceased` must not rebuild.
    #[test]
    fn fold_of_non_cashflow_envelope_leaves_schedule_unchanged() {
        let mut s = CashflowState::empty();
        let t = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let env = EventEnvelope {
            id: EventId::new(),
            occurred_at: t,
            recorded_at: t,
            actor: actor(),
            // A market-family variant the cashflow codec can't decode.
            variant: "MarketEvent::ReturnObserved".into(),
            schema_version: 1,
            payload: vec![],
        };
        s.fold(&env);
        assert!(
            s.schedule.by_month.is_empty(),
            "a non-cashflow envelope must not change the schedule"
        );
    }

    /// The nwn7 gate flag: false on Independent-only schedules, set by a
    /// Nominal flow at construction, and flipped monotonely by a folded
    /// Nominal event (the annuity payout registration path).
    #[test]
    fn has_nominal_flows_tracks_nominal_facets() {
        let d = Date::from_ymd(2026, 3, 1).unwrap();
        let t = Timestamp::from_date(d);
        let flow = |pd: PathDependenceFacet| CashflowEvent::IncomeObserved {
            id: "x".into(),
            category: "y".into(),
            member: MemberId::new(),
            amount: Currency::<USD>::new(Decimal::new(100, 0)),
            at: d,
            facets: FacetBag {
                category: CategoryFacet::Income,
                path_dependence: pd,
                tax: TaxFacet::TaxFree,
                social_insurance: crate::facet::SocialInsuranceFacet::None,
                currency: crate::facet::CurrencyFacet::Usd,
            },
        };

        assert!(!CashflowState::empty().has_nominal_flows());

        // Independent-only schedule → false.
        let mut log = EventLog::in_memory();
        log.append(encode(
            &flow(PathDependenceFacet::Independent),
            EventId::new(),
            t,
            t,
            actor(),
        ))
        .unwrap();
        let mut s = CashflowState::from_log(&log);
        assert!(!s.has_nominal_flows());

        // Folding a Nominal one-shot flips it (and it stays flipped).
        s.fold(&encode(
            &flow(PathDependenceFacet::Nominal),
            EventId::new(),
            t,
            t,
            actor(),
        ));
        assert!(s.has_nominal_flows());
        s.fold(&encode(
            &flow(PathDependenceFacet::Independent),
            EventId::new(),
            t,
            t,
            actor(),
        ));
        assert!(s.has_nominal_flows(), "monotone: never un-flips");

        // Nominal present at construction → true from the schedule scan.
        let mut log2 = EventLog::in_memory();
        log2.append(encode(
            &flow(PathDependenceFacet::Nominal),
            EventId::new(),
            t,
            t,
            actor(),
        ))
        .unwrap();
        assert!(CashflowState::from_log(&log2).has_nominal_flows());
    }

    /// The headline PASS-1 behavior: a path-emitted `RecurringIncomeStopped`,
    /// folded into the LIVE state, drops the member's income to zero in the
    /// months after the stop — proving `view.cashflow()` now reflects mid-path
    /// sampler emissions (a stopped salary), not just the construction-time
    /// plan. Under the old no-op `fold` the post-stop months would STILL show
    /// the income; after this change they are empty.
    ///
    /// Mirrors the runner's fold pattern: build the schedule from a prior log
    /// (the open-ended salary), then fold the stop envelope the way the runner
    /// folds a sampler emission.
    #[test]
    fn fold_recurring_income_stopped_makes_live_schedule_reflect_the_stop() {
        use crate::event::{Period, StopReason};
        use domain::id::RecurringId;

        let m = MemberId::new();
        let rid = RecurringId::new();
        let salary_start = Date::from_ymd(2026, 1, 1).unwrap();

        // Prior log: an open-ended $5,000/mo salary for `m`, started Jan 2026.
        let mut prior = EventLog::in_memory();
        {
            let start_t = Timestamp::from_date(salary_start);
            let started = CashflowEvent::RecurringIncomeStarted {
                id: rid,
                category: "salary".into(),
                member: m,
                amount_per_period: Currency::<USD>::new(Decimal::new(500_000, 2)),
                period: Period::Monthly,
                start: salary_start,
                end: None,
                facets: FacetBag {
                    category: CategoryFacet::Income,
                    path_dependence: PathDependenceFacet::Independent,
                    tax: TaxFacet::EmploymentSalary,
                    social_insurance: crate::facet::SocialInsuranceFacet::None,
                    currency: crate::facet::CurrencyFacet::Usd,
                },
            };
            prior
                .append(encode(&started, EventId::new(), start_t, start_t, actor()))
                .unwrap();
        }

        // Live state built from the prior log: the salary runs every month.
        let mut s = CashflowState::from_log(&prior);
        assert_eq!(
            s.schedule.flows_at(YearMonth::new(2026, 3).unwrap()).len(),
            1,
            "precondition: salary is active in 2026-03 before any stop"
        );
        assert_eq!(
            s.schedule.flows_at(YearMonth::new(2026, 9).unwrap()).len(),
            1,
            "precondition: open-ended salary is active in 2026-09 before any stop"
        );

        // Mid-path: a sampler emits RecurringIncomeStopped at 2026-06 (a
        // separation). Fold it the way the runner folds a sampler emission.
        let stop_at = Date::from_ymd(2026, 6, 1).unwrap();
        let stop_t = Timestamp::from_date(stop_at);
        let stopped = CashflowEvent::RecurringIncomeStopped {
            id: rid,
            at: stop_at,
            reason: StopReason::UserDirected,
        };
        s.fold(&encode(&stopped, EventId::new(), stop_t, stop_t, actor()));

        // Months BEFORE the stop still carry the income…
        assert_eq!(
            s.schedule.flows_at(YearMonth::new(2026, 5).unwrap()).len(),
            1,
            "income before the stop month is preserved"
        );
        // …the stop month and every month AFTER it are now empty in the LIVE
        // schedule (this is exactly what the old no-op fold failed to do).
        assert!(
            s.schedule
                .flows_at(YearMonth::new(2026, 6).unwrap())
                .is_empty(),
            "stop month must be empty after folding the stop into live state"
        );
        assert!(
            s.schedule
                .flows_at(YearMonth::new(2026, 9).unwrap())
                .is_empty(),
            "months after the stop must be empty in the LIVE schedule — \
             proving view.cashflow() reflects the path-emitted stop"
        );
    }

    /// mjyq/bec6 equivalence lock: building from a prefix log and folding the
    /// remaining envelopes one-by-one (the runner's pattern, now through the
    /// incremental cursor) yields exactly the schedule, nominal flag, and
    /// read cache that a from-scratch `from_log` over the FULL log yields —
    /// across one-shots, recurring start/modify/stop, a re-`Started` that
    /// REPLACES a prior stream, a shared `AnyMemberAlive` expense, BOTH
    /// deaths, a projection no-op (`TaxPaid`), and a non-cashflow (market)
    /// envelope.
    #[test]
    fn fold_sequence_equals_from_log_over_full_log() {
        use crate::condition::Condition;
        use crate::event::{Period, RecurringChange, StopReason, TaxJurisdiction, TaxYear};
        use domain::id::{HouseholdId, RecurringId};

        let m_a = MemberId::new();
        let m_b = MemberId::new();
        let rid = RecurringId::new();
        let d0 = Date::from_ymd(2026, 1, 1).unwrap();
        let facets = |cat: CategoryFacet| FacetBag {
            category: cat,
            path_dependence: PathDependenceFacet::Independent,
            tax: TaxFacet::TaxFree,
            social_insurance: crate::facet::SocialInsuranceFacet::None,
            currency: crate::facet::CurrencyFacet::Usd,
        };

        let mut envs: Vec<EventEnvelope> = Vec::new();
        let enc = |ev: &CashflowEvent, at: Date| {
            let t = Timestamp::from_date(at);
            encode(ev, EventId::new(), t, t, actor())
        };
        envs.push(enc(
            &CashflowEvent::RecurringIncomeStarted {
                id: rid,
                category: "salary".into(),
                member: m_a,
                amount_per_period: Currency::<USD>::new(Decimal::new(500_000, 2)),
                period: Period::Monthly,
                start: d0,
                end: None,
                facets: facets(CategoryFacet::Income),
            },
            d0,
        ));
        envs.push(enc(
            &CashflowEvent::ExpenseObserved {
                id: "rent".into(),
                category: "housing".into(),
                payer: m_b,
                amount: Currency::<USD>::new(Decimal::new(200_000, 2)),
                at: Date::from_ymd(2026, 2, 1).unwrap(),
                facets: facets(CategoryFacet::Essential),
            },
            Date::from_ymd(2026, 2, 1).unwrap(),
        ));
        // Shared household expense: survives the first death (m_b, below),
        // stops at the LAST death (m_a, near the end) — tmkt semantics under
        // the incremental fold's death-rebuild path.
        envs.push(enc(
            &CashflowEvent::RecurringExpenseStarted {
                id: RecurringId::new(),
                category: "living_expenses".into(),
                payer: m_a,
                amount_per_period: Currency::<USD>::new(Decimal::new(300_000, 2)),
                period: Period::Monthly,
                start: Date::from_ymd(2026, 3, 1).unwrap(),
                end: None,
                facets: facets(CategoryFacet::Essential),
                condition: Condition::AnyMemberAlive(vec![m_a, m_b]),
            },
            Date::from_ymd(2026, 3, 1).unwrap(),
        ));
        envs.push(enc(
            &CashflowEvent::RecurringIncomeModified {
                id: rid,
                change: RecurringChange::AmountSet(Currency::<USD>::new(Decimal::new(600_000, 2))),
                at: Date::from_ymd(2026, 4, 1).unwrap(),
            },
            Date::from_ymd(2026, 4, 1).unwrap(),
        ));
        // Projection no-op: must not disturb equivalence.
        envs.push(enc(
            &CashflowEvent::TaxPaid {
                jurisdiction: TaxJurisdiction::Us,
                year: TaxYear(2026),
                amount: Currency::<USD>::new(Decimal::new(1_000_000, 2)),
                paid_at: Date::from_ymd(2026, 12, 1).unwrap(),
            },
            Date::from_ymd(2026, 12, 1).unwrap(),
        ));
        // Non-cashflow envelope (undecodable by this codec).
        {
            let t = Timestamp::from_date(Date::from_ymd(2027, 1, 1).unwrap());
            envs.push(EventEnvelope {
                id: EventId::new(),
                occurred_at: t,
                recorded_at: t,
                actor: actor(),
                variant: "MarketEvent::ReturnObserved".into(),
                schema_version: 1,
                payload: vec![],
            });
        }
        envs.push(enc(
            &CashflowEvent::RecurringIncomeStopped {
                id: rid,
                at: Date::from_ymd(2027, 6, 1).unwrap(),
                reason: StopReason::EmploymentEnded,
            },
            Date::from_ymd(2027, 6, 1).unwrap(),
        ));
        // Death of the expense payer (a MemberDeceased the fold must apply).
        {
            let at = Date::from_ymd(2028, 3, 10).unwrap();
            let ev = plan::HouseholdEvent::MemberDeceased {
                household: HouseholdId::new(),
                member: m_b,
                wealth_at_death: Currency::<USD>::new(Decimal::ZERO),
            };
            envs.push(plan::build_event(
                &ev,
                EventId::new(),
                Timestamp::from_date(at),
                actor(),
            ));
        }
        // A Nominal one-shot folded in-path (exercises has_nominal + cache).
        envs.push(enc(
            &CashflowEvent::IncomeObserved {
                id: "annuity".into(),
                category: "annuity_payout_nominal".into(),
                member: m_a,
                amount: Currency::<USD>::new(Decimal::new(70_000, 2)),
                at: Date::from_ymd(2028, 6, 1).unwrap(),
                facets: FacetBag {
                    path_dependence: PathDependenceFacet::Nominal,
                    ..facets(CategoryFacet::Income)
                },
            },
            Date::from_ymd(2028, 6, 1).unwrap(),
        ));
        // Re-Start of the SAME RecurringId: `start_stream` REPLACES the prior
        // (stopped) stream, so the fold must take the rebuild path, not the
        // fresh-Started insert path.
        envs.push(enc(
            &CashflowEvent::RecurringIncomeStarted {
                id: rid,
                category: "salary_again".into(),
                member: m_a,
                amount_per_period: Currency::<USD>::new(Decimal::new(450_000, 2)),
                period: Period::Monthly,
                start: Date::from_ymd(2028, 9, 1).unwrap(),
                end: Some(Date::from_ymd(2030, 12, 31).unwrap()),
                facets: facets(CategoryFacet::Income),
            },
            Date::from_ymd(2028, 9, 1).unwrap(),
        ));
        // Second death (m_a): truncates the re-started salary AND stops the
        // shared AnyMemberAlive expense at the LAST death.
        {
            let at = Date::from_ymd(2029, 5, 10).unwrap();
            let ev = plan::HouseholdEvent::MemberDeceased {
                household: HouseholdId::new(),
                member: m_a,
                wealth_at_death: Currency::<USD>::new(Decimal::ZERO),
            };
            envs.push(plan::build_event(
                &ev,
                EventId::new(),
                Timestamp::from_date(at),
                actor(),
            ));
        }

        // Every prefix split: from_log(prefix) + fold(rest) == from_log(full).
        let mut full_log = EventLog::in_memory();
        for env in &envs {
            full_log.append(env.clone()).unwrap();
        }
        let want = CashflowState::from_log(&full_log);
        for split in 0..=envs.len() {
            let mut prefix_log = EventLog::in_memory();
            for env in &envs[..split] {
                prefix_log.append(env.clone()).unwrap();
            }
            let mut got = CashflowState::from_log(&prefix_log);
            for env in &envs[split..] {
                got.fold(env);
            }
            assert_eq!(
                got.schedule, want.schedule,
                "schedule diverged at split {split}"
            );
            assert_eq!(
                got.has_nominal, want.has_nominal,
                "has_nominal diverged at split {split}"
            );
            // The read cache must match the from-scratch one ENTRY-FOR-ENTRY
            // (not just in length): the incremental splice paths insert
            // classifications at computed positions.
            assert_eq!(
                got.read_cache, want.read_cache,
                "read cache diverged at split {split}"
            );
        }
    }

    // ---- bec6 prefix-split equivalence proptest ----

    use proptest::prelude::*;

    /// One generated path event. Indexes reference small shared pools so
    /// streams, modifications, stops, deaths, re-starts and one-shots collide
    /// on the same members / recurring ids — exercising every incremental
    /// fold path (one-shot splice, fresh-`Started` splice, re-`Started`
    /// rebuild, modify/stop rebuild, death rebuild) against the from-scratch
    /// projection. `cad`/`nominal` flags vary the read-cache classification
    /// (CAD flows cache `usd_f64: None`; Nominal flips the deflation gate).
    #[derive(Debug, Clone)]
    enum SpecEvent {
        OneShotIncome {
            member: usize,
            amount: i64,
            at: (i32, u32),
            nominal: bool,
            cad: bool,
        },
        OneShotExpense {
            member: usize,
            amount: i64,
            at: (i32, u32),
        },
        StartIncome {
            rid: usize,
            member: usize,
            amount: i64,
            start: (i32, u32),
            end: Option<(i32, u32)>,
            cad: bool,
        },
        StartExpense {
            rid: usize,
            member: usize,
            amount: i64,
            start: (i32, u32),
            end: Option<(i32, u32)>,
            cond: u8,
        },
        Modify {
            rid: usize,
            amount: i64,
            at: (i32, u32),
        },
        Stop {
            rid: usize,
            at: (i32, u32),
        },
        Death {
            member: usize,
            at: (i32, u32),
        },
    }

    fn ymp() -> impl Strategy<Value = (i32, u32)> {
        (2026i32..2034, 1u32..=12)
    }

    fn spec_event() -> impl Strategy<Value = SpecEvent> {
        prop_oneof![
            (0usize..3, 1i64..10_000, ymp(), any::<bool>(), any::<bool>()).prop_map(
                |(member, amount, at, nominal, cad)| SpecEvent::OneShotIncome {
                    member,
                    amount,
                    at,
                    nominal,
                    cad
                }
            ),
            (0usize..3, 1i64..10_000, ymp()).prop_map(|(member, amount, at)| {
                SpecEvent::OneShotExpense { member, amount, at }
            }),
            (
                0usize..5,
                0usize..3,
                1i64..10_000,
                ymp(),
                proptest::option::of(ymp()),
                any::<bool>()
            )
                .prop_map(|(rid, member, amount, start, end, cad)| {
                    SpecEvent::StartIncome {
                        rid,
                        member,
                        amount,
                        start,
                        end,
                        cad,
                    }
                }),
            (
                0usize..5,
                0usize..3,
                1i64..10_000,
                ymp(),
                proptest::option::of(ymp()),
                0u8..4
            )
                .prop_map(|(rid, member, amount, start, end, cond)| {
                    SpecEvent::StartExpense {
                        rid,
                        member,
                        amount,
                        start,
                        end,
                        cond,
                    }
                }),
            (0usize..5, 1i64..10_000, ymp()).prop_map(|(rid, amount, at)| SpecEvent::Modify {
                rid,
                amount,
                at
            }),
            (0usize..5, ymp()).prop_map(|(rid, at)| SpecEvent::Stop { rid, at }),
            (0usize..3, ymp()).prop_map(|(member, at)| SpecEvent::Death { member, at }),
        ]
    }

    /// `id_salts[i]` drives envelope `i`'s `EventId`
    /// (`from_path_local(salt, i)` — unique, since `i` is unique), so
    /// consecutive envelopes carry ARBITRARILY-ORDERED ids. Production paths
    /// mix plan-compiled UUID-v7 ids with path-local counter ids (iwtd), so a
    /// folded stream's `source_event` can sort BELOW already-scheduled ones —
    /// while `EventId::new()` is in-process monotonic and would never
    /// exercise the splice paths' position search (verified by mutation: an
    /// append-at-end insert survives a monotonic-id version of this test).
    fn build_envs(spec: &[SpecEvent], id_salts: &[u64]) -> Vec<EventEnvelope> {
        use crate::condition::Condition;
        use crate::event::{Period, RecurringChange, StopReason};
        use domain::id::{HouseholdId, RecurringId};

        let members: Vec<MemberId> = (0..3).map(|_| MemberId::new()).collect();
        let rids: Vec<RecurringId> = (0..5).map(|_| RecurringId::new()).collect();
        let mk = |(y, m): (i32, u32)| Date::from_ymd(y, m, 1).unwrap();
        let money = |n: i64| Currency::<USD>::new(Decimal::new(n * 100, 2));
        let bag = |cat: CategoryFacet, nominal: bool, cad: bool| FacetBag {
            category: cat,
            path_dependence: if nominal {
                PathDependenceFacet::Nominal
            } else {
                PathDependenceFacet::Independent
            },
            tax: TaxFacet::TaxFree,
            social_insurance: crate::facet::SocialInsuranceFacet::None,
            currency: if cad {
                crate::facet::CurrencyFacet::Cad
            } else {
                crate::facet::CurrencyFacet::Usd
            },
        };

        let mut envs: Vec<EventEnvelope> = Vec::new();
        for (i, s) in spec.iter().enumerate() {
            let event_id = EventId::from_path_local(id_salts[i % id_salts.len()], i as u64);
            let (ev, at): (CashflowEvent, Date) = match s {
                SpecEvent::OneShotIncome {
                    member,
                    amount,
                    at,
                    nominal,
                    cad,
                } => (
                    CashflowEvent::IncomeObserved {
                        id: "oneshot".into(),
                        category: "income".into(),
                        member: members[*member],
                        amount: money(*amount),
                        at: mk(*at),
                        facets: bag(CategoryFacet::Income, *nominal, *cad),
                    },
                    mk(*at),
                ),
                SpecEvent::OneShotExpense { member, amount, at } => (
                    CashflowEvent::ExpenseObserved {
                        id: "rent".into(),
                        category: "housing".into(),
                        payer: members[*member],
                        amount: money(*amount),
                        at: mk(*at),
                        facets: bag(CategoryFacet::Essential, false, false),
                    },
                    mk(*at),
                ),
                SpecEvent::StartIncome {
                    rid,
                    member,
                    amount,
                    start,
                    end,
                    cad,
                } => (
                    CashflowEvent::RecurringIncomeStarted {
                        id: rids[*rid],
                        category: "salary".into(),
                        member: members[*member],
                        amount_per_period: money(*amount),
                        period: Period::Monthly,
                        start: mk(*start),
                        end: end.map(mk),
                        facets: bag(CategoryFacet::Income, false, *cad),
                    },
                    mk(*start),
                ),
                SpecEvent::StartExpense {
                    rid,
                    member,
                    amount,
                    start,
                    end,
                    cond,
                } => {
                    let payer = members[*member];
                    let condition = match cond {
                        0 => Condition::MemberAlive(payer),
                        1 => Condition::AnyMemberAlive(vec![members[0], members[1]]),
                        2 => Condition::AllMembersAlive(vec![members[1], members[2]]),
                        _ => Condition::Always,
                    };
                    (
                        CashflowEvent::RecurringExpenseStarted {
                            id: rids[*rid],
                            category: "expense".into(),
                            payer,
                            amount_per_period: money(*amount),
                            period: Period::Monthly,
                            start: mk(*start),
                            end: end.map(mk),
                            facets: bag(CategoryFacet::Discretionary, false, false),
                            condition,
                        },
                        mk(*start),
                    )
                }
                SpecEvent::Modify { rid, amount, at } => (
                    CashflowEvent::RecurringIncomeModified {
                        id: rids[*rid],
                        change: RecurringChange::AmountSet(money(*amount)),
                        at: mk(*at),
                    },
                    mk(*at),
                ),
                SpecEvent::Stop { rid, at } => (
                    CashflowEvent::RecurringIncomeStopped {
                        id: rids[*rid],
                        at: mk(*at),
                        reason: StopReason::UserDirected,
                    },
                    mk(*at),
                ),
                SpecEvent::Death { member, at } => {
                    let d = mk(*at);
                    let ev = plan::HouseholdEvent::MemberDeceased {
                        household: HouseholdId::new(),
                        member: members[*member],
                        wealth_at_death: Currency::<USD>::new(Decimal::ZERO),
                    };
                    envs.push(plan::build_event(
                        &ev,
                        event_id,
                        Timestamp::from_date(d),
                        actor(),
                    ));
                    continue;
                }
            };
            let t = Timestamp::from_date(at);
            envs.push(encode(&ev, event_id, t, t, actor()));
        }
        envs
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(64))]

        /// bec6 equivalence lock: for EVERY prefix split of an arbitrary
        /// event sequence, `from_log(prefix)` + `fold(rest)` equals
        /// `from_log(full)` — schedule, nominal flag, and read cache. This is
        /// the property that makes the incremental cursor a pure perf swap.
        #[test]
        fn prefix_split_fold_equals_from_log(
            spec in proptest::collection::vec(spec_event(), 0..16),
            id_salts in proptest::collection::vec(any::<u64>(), 1..16),
        ) {
            let envs = build_envs(&spec, &id_salts);
            let horizon = Date::from_ymd(2040, 1, 1).unwrap();
            let mut full_log = EventLog::in_memory();
            for env in &envs {
                full_log.append(env.clone()).unwrap();
            }
            let want = CashflowState::from_log_with_horizon(&full_log, horizon);
            for split in 0..=envs.len() {
                let mut prefix = EventLog::in_memory();
                for env in &envs[..split] {
                    prefix.append(env.clone()).unwrap();
                }
                let mut got = CashflowState::from_log_with_horizon(&prefix, horizon);
                for env in &envs[split..] {
                    got.fold(env);
                }
                prop_assert_eq!(
                    &got.schedule, &want.schedule,
                    "schedule diverged at split {}", split
                );
                prop_assert_eq!(
                    got.has_nominal, want.has_nominal,
                    "has_nominal diverged at split {}", split
                );
                prop_assert_eq!(
                    &got.read_cache, &want.read_cache,
                    "read cache diverged at split {}", split
                );
            }
        }
    }
}
