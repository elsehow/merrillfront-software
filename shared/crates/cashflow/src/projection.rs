//! `schedule_from_log` — folds `CashflowEvent` envelopes into a
//! `CashflowSchedule`.
//!
//! Recurring streams need cross-event state (a `Modified` references a
//! prior `Started` by `RecurringId`), so the projector doesn't fit the
//! per-event `events::Projection` pattern cleanly. Instead, a free
//! function walks the log once, tracks active streams in a `HashMap`,
//! and emits per-month flows at the end of the walk.
//!
//! **Phase 2a populates:**
//! - `*Observed` and `*Planned` events → one realized flow per event.
//! - `Recurring*Started` with `Period::Monthly` → one flow per month
//!   from `start` to `end` (or horizon).
//! - `Recurring*Modified` → splits the active stream's amount into
//!   segments (old amount before `at`, new amount from `at` onward), in
//!   date order: one dated before a later step applies from its date and
//!   the later steps apply to what it left.
//! - `Recurring*Stopped` → truncates the active stream at the stop date.
//!
//! **Phase 2a defers:**
//! - Non-monthly periods. `Period::Monthly` is the only variant in the
//!   enum today; other periods will land with their first consumer.
//! - Inflation adjustment isn't applied. Amounts flow through as written;
//!   when a `MarketEvent::InflationObserved` stream lands, the projection
//!   will scale per-month amounts by a cumulative-inflation factor.
//! - Path-dependent gating beyond mortality (employment/disability) —
//!   `PathDependenceFacet::Independent` is the only variant today.
//!
//! **Mortality termination (v1.1.6+, closes merrillfront-0by):**
//! `schedule_from_log` consumes `HouseholdEvent::MemberDeceased` events
//! in the log. When observed, every active stream tagged with the
//! deceased member is capped at the death timestamp via `stop_stream`.
//! Streams started after a member's death realize no flows.
//!
//! This makes the projection naturally suited for two call contexts:
//!
//! - **Strategy planning view** (`CashflowState::from_log(plan_log)`
//!   at runner init): plan log has no `MemberDeceased` events → no
//!   termination → strategies see full hand-declared targets. Correct:
//!   strategies plan against the full target because at plan time
//!   they don't know who dies when.
//! - **Per-path scoring view** (`CashflowState::from_log(path_log)`
//!   at scoring time): path log has sampled `MemberDeceased` events →
//!   termination active → realized targets cap at member-death
//!   timestamps. Correct: scoring measures against mortality-realized
//!   reality, not against streams the donor isn't alive to fund.

use crate::condition::Condition;
use crate::event::{CashflowEvent, RecurringChange};
use crate::facet::FacetBag;
use crate::schedule::{CashflowSchedule, Direction, RealizedCashflow, YearMonth};
use domain::currency::{Currency, USD};
use domain::id::{EventId, MemberId, RecurringId};
use domain::time::Date;
use events::{EventEnvelope, EventLog};
use rust_decimal::Decimal;
use smol_str::SmolStr;
use std::collections::HashMap;

#[derive(Debug, Clone)]
struct StreamSegment {
    /// First month this segment's amount applies.
    start_ym: YearMonth,
    /// Last month this segment's amount applies (inclusive). `None` means
    /// "open-ended; emit up to horizon."
    end_inclusive: Option<YearMonth>,
    /// Per-month amount (already monthly-normalized).
    amount_per_month: Currency<USD>,
    /// The modification that opened this segment, applied to the amount of
    /// the segment before it; `None` for a stream's first segment. Kept so a
    /// modification dated before a later one can be put in date order and
    /// the later segments worked out again from it.
    change: Option<RecurringChange>,
}

#[derive(Debug, Clone)]
struct ActiveStream {
    source_event: EventId,
    member: MemberId,
    direction: Direction,
    facets: FacetBag,
    /// Aliveness precondition driving death-truncation (tmkt / ADR 0048
    /// interim slice). Income streams are always `MemberAlive(member)`;
    /// expense streams carry their event's declared condition.
    condition: Condition,
    segments: Vec<StreamSegment>,
}

/// The date at which `cond` became unsatisfiable given the deaths recorded
/// in `deceased` — the death that extinguished the flow — or `None` while
/// the condition can still hold. Drives recurring-stream death-truncation:
/// `MemberAlive` dies with its member; `AnyMemberAlive` with the LAST
/// listed member (survivor-phase continuation — tmkt); `AllMembersAlive`
/// with the FIRST; `Always` never. A degenerate empty member list never
/// stops (treated as `Always`; the plan-loader never emits one).
fn condition_stop_date(cond: &Condition, deceased: &HashMap<MemberId, Date>) -> Option<Date> {
    match cond {
        Condition::Always => None,
        Condition::MemberAlive(m) => deceased.get(m).copied(),
        Condition::AnyMemberAlive(ids) => {
            let mut latest: Option<Date> = None;
            for m in ids {
                match deceased.get(m) {
                    // Someone listed is still alive — still payable.
                    None => return None,
                    Some(d) => latest = Some(latest.map_or(*d, |l| l.max(*d))),
                }
            }
            latest
        }
        Condition::AllMembersAlive(ids) => {
            ids.iter().filter_map(|m| deceased.get(m)).min().copied()
        }
    }
}

/// One per-period occurrence produced by expanding a recurring stream
/// (or a one-shot planned/observed event): the smallest reusable unit
/// shared between `schedule_from_log` (frictionless wealth path) and
/// `recurring_and_planned_income_observed` (tax layer). Carries the
/// stream's `member`/`facets` and the per-period amount so neither
/// consumer re-derives proration/growth.
pub(crate) struct Occurrence {
    pub(crate) source_event: EventId,
    pub(crate) member: MemberId,
    pub(crate) direction: Direction,
    pub(crate) amount: Currency<USD>,
    pub(crate) at_ym: YearMonth,
    pub(crate) facets: FacetBag,
    pub(crate) condition: Condition,
}

impl Occurrence {
    /// The month + realized flow this occurrence contributes to a schedule —
    /// THE single `Occurrence` → `RealizedCashflow` construction point, shared
    /// by [`schedule_from_decoded`] and the incremental
    /// [`CashflowState::fold`](crate::state::CashflowState) so the two can
    /// never disagree on a flow's fields. Recurring flows carry their declared
    /// condition (tmkt): income = `MemberAlive(member)`; expenses = the source
    /// event's condition (shared household expenses = `AnyMemberAlive`).
    pub(crate) fn into_realized(self) -> (YearMonth, RealizedCashflow) {
        (
            self.at_ym,
            RealizedCashflow {
                source_event: self.source_event,
                member: self.member,
                direction: self.direction,
                amount: self.amount,
                facets: self.facets,
                condition: self.condition,
            },
        )
    }
}

/// One schedule-relevant event, decoded once from its envelope (mjyq).
///
/// The schedule projection reads exactly two envelope families — decodable
/// `CashflowEvent`s and `HouseholdEvent::MemberDeceased` — and decoding is
/// pure (fixed bytes → same value), so a walk over envelopes and a walk over
/// the corresponding `DecodedScheduleEvent`s feed the fold the identical
/// event sequence. [`CashflowState`](crate::state::CashflowState) retains
/// these instead of mirroring whole envelopes, so its per-fold schedule
/// rebuild never re-decodes the accumulated path (the serde/decode cost that
/// dominated the old whole-log re-projection).
#[derive(Debug, Clone)]
pub(crate) struct DecodedScheduleEvent {
    /// The envelope's `EventId` — the `source_event` the projection stamps on
    /// every flow (and the j515.7 deterministic-emission sort key).
    pub(crate) source_event: EventId,
    pub(crate) kind: ScheduleEventKind,
}

#[derive(Debug, Clone)]
pub(crate) enum ScheduleEventKind {
    Cashflow(CashflowEvent),
    /// `at` is the envelope's `occurred_at` date — the death date the
    /// truncation logic reads (the same expression the envelope walk used).
    MemberDeceased {
        member: MemberId,
        at: Date,
    },
}

/// Decode one envelope into the projection's vocabulary, or `None` when the
/// projection would ignore it. THE single relevance/decode point for the
/// schedule fold — kept in lockstep with the match arms in
/// [`RecurringStreamState::advance_decoded`] and [`schedule_from_decoded`].
///
/// `None` covers: non-cashflow families (market returns, trades, account /
/// preference events), undecodable payloads (skip-and-continue, as everywhere
/// in the projector), a `MemberDeceased` whose household decode fails (the
/// envelope walk skipped it too), and the three projection no-op cashflow
/// variants (`TaxPaid`, `DisabilityInsuranceConfigured`,
/// `HousingPurchaseConfigured`) — folding any of
/// these never changes a schedule, so callers may also skip the rebuild such
/// an envelope used to trigger.
pub(crate) fn decode_schedule_event(env: &EventEnvelope) -> Option<DecodedScheduleEvent> {
    if env.variant == plan::codec::household::MEMBER_DECEASED_VARIANT {
        let Ok(plan::HouseholdEvent::MemberDeceased { member, .. }) =
            plan::codec::household::decode(env)
        else {
            return None;
        };
        return Some(DecodedScheduleEvent {
            source_event: env.id,
            kind: ScheduleEventKind::MemberDeceased {
                member,
                at: env.occurred_at.date(),
            },
        });
    }
    match crate::codec::decode(env).ok()? {
        // Projection no-ops (see the `schedule_from_decoded` arms for the
        // rationale): retaining them would only trigger no-op rebuilds.
        CashflowEvent::TaxPaid { .. }
        | CashflowEvent::TaxRefunded { .. }
        | CashflowEvent::DisabilityInsuranceConfigured { .. }
        | CashflowEvent::HousingPurchaseConfigured { .. } => None,
        ev => Some(DecodedScheduleEvent {
            source_event: env.id,
            kind: ScheduleEventKind::Cashflow(ev),
        }),
    }
}

/// The recurring-stream fold state, lifted out of the walk so it can be
/// driven either whole-log (one `advance(log.iter())`) or incrementally
/// (a sequence of `advance` calls over chunks of the log) — the two are
/// equivalent because the fold is order-preserving and segment amounts are
/// path-independent (see the module header). Holds the active streams keyed
/// by `RecurringId` plus the per-member death dates used for `MemberDeceased`
/// truncation and the start-after-death check.
///
/// This is the single fold implementation; [`RecurringStreamState::emit_windowed`]
/// is the single emission implementation. Both `schedule_from_log` and the
/// tax-layer materializers are thin drivers over this type, so wealth and tax
/// can never disagree about recurring income.
#[derive(Clone)]
pub struct RecurringStreamState {
    active: HashMap<RecurringId, ActiveStream>,
    deceased: HashMap<MemberId, Date>,
    opening: Option<Date>,
}

impl Default for RecurringStreamState {
    fn default() -> Self {
        Self::new()
    }
}

impl RecurringStreamState {
    /// An empty fold state.
    pub fn new() -> Self {
        Self {
            active: HashMap::new(),
            deceased: HashMap::new(),
            opening: None,
        }
    }

    /// Fold a batch of envelopes (in log order) into the state. The per-envelope
    /// match arms — `MemberDeceased` truncation (incl. the start-after-death
    /// stop check), `Recurring*Started`/`Modified`/`Stopped` — are applied
    /// verbatim; undecodable envelopes and non-stream variants are skipped with
    /// the same best-effort policy as the rest of the projector. Order-preserving:
    /// chunking `log.iter()` at arbitrary boundaries and calling `advance` per
    /// chunk yields the same state as a single `advance(log.iter())`.
    pub fn advance<'a>(&mut self, new: impl Iterator<Item = &'a EventEnvelope>) {
        for env in new {
            if let Some(decoded) = decode_schedule_event(env) {
                self.advance_decoded(&decoded);
            }
        }
    }

    /// Fold one pre-decoded schedule event — the per-event arms of
    /// [`Self::advance`], split out so a retained `Vec<DecodedScheduleEvent>`
    /// (mjyq) drives the same fold without re-decoding envelopes. `advance`
    /// is `decode_schedule_event` ∘ this, so the two entry points can never
    /// disagree.
    pub(crate) fn advance_decoded(&mut self, decoded: &DecodedScheduleEvent) {
        match &decoded.kind {
            ScheduleEventKind::Cashflow(event) => {
                self.observe_cashflow(decoded.source_event, event)
            }
            ScheduleEventKind::MemberDeceased { member, at } => self.observe_death(*member, *at),
        }
    }

    /// Apply an already decoded death through the same recurring-stream fold.
    pub fn observe_death(&mut self, member: MemberId, at: Date) {
        self.deceased.insert(member, at);
        // Stop every stream whose aliveness condition this death
        // extinguished, at the extinguishing death's date (tmkt:
        // an `AnyMemberAlive` shared expense survives the first
        // death and stops at the LAST). Re-stopping an
        // already-capped stream is idempotent (stop_stream mins).
        let to_stop: Vec<(RecurringId, Date)> = self
            .active
            .iter()
            .filter_map(|(id, s)| {
                condition_stop_date(&s.condition, &self.deceased).map(|d| (*id, d))
            })
            .collect();
        for (id, d) in to_stop {
            stop_stream(&mut self.active, id, d);
        }
    }

    /// Apply an already decoded cashflow through the same recurring-stream fold.
    /// The source envelope identity is retained for deterministic emission order.
    /// One-shot observations do not alter recurring schedules. Callers admitting
    /// a fallible batch must stage this state until the whole batch is valid.
    pub fn observe_cashflow(&mut self, source_event: EventId, event: &CashflowEvent) {
        match event {
            CashflowEvent::TaxYearOpening { as_of, .. } => self.opening = Some(*as_of),
            CashflowEvent::RecurringIncomeStarted {
                id,
                member,
                amount_per_period,
                start,
                end,
                facets,
                ..
            } => {
                start_stream(
                    &mut self.active,
                    *id,
                    source_event,
                    *member,
                    Direction::In,
                    *amount_per_period,
                    *start,
                    *end,
                    facets.clone(),
                    // Earned/recurring income always dies with its member.
                    Condition::MemberAlive(*member),
                );
                if let Some(&death_date) = self.deceased.get(member) {
                    stop_stream(&mut self.active, *id, death_date);
                }
            }
            CashflowEvent::RecurringExpenseStarted {
                id,
                payer,
                amount_per_period,
                start,
                end,
                facets,
                condition,
                ..
            } => {
                start_stream(
                    &mut self.active,
                    *id,
                    source_event,
                    *payer,
                    Direction::Out,
                    *amount_per_period,
                    *start,
                    *end,
                    facets.clone(),
                    condition.clone(),
                );
                // Started after the condition was already extinguished
                // (e.g. a shared expense started after both adults died):
                // truncate at the extinguishing death.
                if let Some(s) = self.active.get(id) {
                    if let Some(d) = condition_stop_date(&s.condition, &self.deceased) {
                        stop_stream(&mut self.active, *id, d);
                    }
                }
            }
            CashflowEvent::RecurringIncomeModified { id, change, at }
            | CashflowEvent::RecurringExpenseModified { id, change, at } => {
                modify_stream(&mut self.active, *id, change, *at);
            }
            CashflowEvent::RecurringIncomeStopped { id, at, .. }
            | CashflowEvent::RecurringExpenseStopped { id, at, .. } => {
                stop_stream(&mut self.active, *id, *at);
            }
            // One-shot and non-stream variants are handled by the caller;
            // this fold tracks only recurring streams.
            _ => {}
        }
    }

    /// Expand the current active streams into per-month `Occurrence`s, bounding
    /// the EMISSION to `[emit_from, emit_through]` (each inclusive; `None` =
    /// unbounded on that side). `horizon_end` caps UNBOUNDED segments; the window
    /// only trims which already-correct months are emitted.
    ///
    /// Byte-identical to filtering an unbounded expansion to the same window:
    /// (1) per-month amounts are segment-CONSTANT (no cumulative growth at this
    /// phase — see the module header), so trimming months never changes a
    /// surviving month's amount; (2) `emit_through` only ever trims months a
    /// downstream year filter would drop anyway.
    pub(crate) fn emit_windowed(
        &self,
        emit_from: Option<YearMonth>,
        emit_through: Option<YearMonth>,
        horizon_end: Date,
    ) -> Vec<Occurrence> {
        let horizon_ym = YearMonth::from_date(horizon_end);
        // Sort by `source_event` so emission order is deterministic across
        // process runs — `active: HashMap<...>` has hash-randomized iteration
        // order, which would otherwise reorder FP additions in `sum_by_mfn`
        // and break run-to-run byte-identity at the ULP level.
        //
        // INVARIANT (j515.7): this ordering relies on every `source_event` being
        // a path-local monotonic-counter `EventId` (never a UUID-v7-minted one).
        // Counter ids only shift uniformly upward within a path, so extra mints
        // can never invert this order; a timestamp-minted (UUID-v7) `EventId`
        // mixed in here could reorder the FP additions in `sum_by_mfn` and
        // silently break score byte-identity.
        let mut active_sorted: Vec<&ActiveStream> = self.active.values().collect();
        active_sorted.sort_by_key(|s| s.source_event);
        let mut out = Vec::new();
        for stream in active_sorted {
            emit_stream_occurrences(
                stream,
                emit_from,
                emit_through,
                horizon_ym,
                self.opening,
                &mut out,
            );
        }
        out
    }

    /// Is `id` currently tracked (started at least once on this path, possibly
    /// already stopped/truncated — stopping never removes the map entry)?
    /// Drives the incremental fold's fast path
    /// ([`CashflowState::fold`](crate::state::CashflowState)): a FRESH
    /// `Started` only ADDS occurrences, while a re-`Started` REPLACES the
    /// prior stream (`start_stream` is a map insert — 1npe) and so needs a
    /// recurring rebuild to drop the replaced stream's flows.
    pub(crate) fn has_stream(&self, id: &RecurringId) -> bool {
        self.active.contains_key(id)
    }

    /// The per-month occurrences of stream `id` ALONE, unbounded window,
    /// horizon-capped — exactly the occurrences this stream contributes to
    /// `emit_windowed(None, None, horizon_end)`, in the same order (the
    /// shared [`emit_stream_occurrences`] expansion). Empty if `id` is
    /// unknown.
    pub(crate) fn emit_stream_windowed(
        &self,
        id: &RecurringId,
        horizon_end: Date,
    ) -> Vec<Occurrence> {
        let mut out = Vec::new();
        if let Some(stream) = self.active.get(id) {
            emit_stream_occurrences(
                stream,
                None,
                None,
                YearMonth::from_date(horizon_end),
                self.opening,
                &mut out,
            );
        }
        out
    }

    /// Materialize this state's recurring INCOME streams into per-period
    /// `IncomeObserved` events for tax year `year` — the year-scoped slice the
    /// tax layer's `return_for_year(year)` bucket reads (merrillfront-pjan).
    /// Windows the emission to `[year-01, year-12]`, caps unbounded segments at
    /// `horizon_end`, keeps inflows landing in `year`, and converts each to an
    /// `IncomeObserved` (`materialized:{source_event}` id, `recurring_income`
    /// category, first-of-month date). The source stream's whole `FacetBag`
    /// rides through unchanged.
    pub fn materialize_year(&self, year: i32, horizon_end: Date) -> Vec<CashflowEvent> {
        let from = YearMonth::new(year, 1).expect("month 1 is valid");
        let through = YearMonth::new(year, 12).expect("month 12 is valid");
        let mut out = Vec::new();
        for occ in self.emit_windowed(Some(from), Some(through), horizon_end) {
            if occ.direction != Direction::In || occ.at_ym.year() != year {
                continue;
            }
            out.push(occurrence_to_income_observed(occ));
        }
        out
    }
}

/// Expand ONE stream's segments into per-month `Occurrence`s, appending to
/// `out` — the per-stream body of [`RecurringStreamState::emit_windowed`],
/// shared with [`RecurringStreamState::emit_stream_windowed`] so the
/// single-stream emission can never diverge from the all-streams one.
/// Unbounded segments are capped at `horizon_ym`; the optional
/// `emit_from`/`emit_through` window only trims which already-correct months
/// are emitted (see `emit_windowed`'s byte-identity note).
fn emit_stream_occurrences(
    stream: &ActiveStream,
    emit_from: Option<YearMonth>,
    emit_through: Option<YearMonth>,
    horizon_ym: YearMonth,
    opening: Option<Date>,
    out: &mut Vec<Occurrence>,
) {
    for seg in &stream.segments {
        let mut end = seg.end_inclusive.unwrap_or(horizon_ym);
        if let Some(through) = emit_through {
            if through < end {
                end = through;
            }
        }
        // Start at the segment's first month, or `emit_from` if that is
        // later — windowing the emission without changing any amount.
        let mut ym = match emit_from {
            Some(from) if from > seg.start_ym => from,
            _ => seg.start_ym,
        };
        while ym <= end {
            if opening.is_some_and(|date| ym < YearMonth::from_date(date)) {
                ym = ym.next();
                continue;
            }
            let amount = if let Some(date) =
                opening.filter(|date| ym == YearMonth::from_date(*date))
            {
                let fraction =
                    rust_decimal::Decimal::try_from(crate::event::remaining_month_fraction(date))
                        .unwrap();
                Currency::<USD>::new(seg.amount_per_month.amount() * fraction)
            } else {
                seg.amount_per_month
            };
            out.push(Occurrence {
                source_event: stream.source_event,
                member: stream.member,
                direction: stream.direction,
                amount,
                at_ym: ym,
                facets: stream.facets.clone(),
                condition: stream.condition.clone(),
            });
            ym = ym.next();
        }
    }
}

/// Walk the log once, building the final active-stream state, then expand each
/// active stream's segments into per-month `Occurrence`s up to `horizon_end`.
/// Thin driver over [`RecurringStreamState`].
fn expand_recurring_streams(log: &EventLog, horizon_end: Date) -> Vec<Occurrence> {
    let mut state = RecurringStreamState::new();
    state.advance(log.iter());
    state.emit_windowed(None, None, horizon_end)
}

pub fn schedule_from_log(log: &EventLog, horizon_end: Date) -> CashflowSchedule {
    // Decode once, then project. The decoded walk feeds the fold the same
    // event sequence the old envelope walk did (decode is pure), but the log
    // is decoded ONCE instead of twice (one-shot walk + stream expansion).
    let events: Vec<DecodedScheduleEvent> = log.iter().filter_map(decode_schedule_event).collect();
    schedule_from_decoded(&events, horizon_end)
}

/// Project a schedule from pre-decoded events (mjyq) — the body of
/// [`schedule_from_log`], reusable by
/// [`CashflowState::fold`](crate::state::CashflowState) so a per-fold rebuild
/// never re-decodes the accumulated path. Same two passes as always: one-shot
/// flows appended in event order, then the recurring-stream expansion (sorted
/// by `source_event` for run-to-run determinism — the FP-addition order in
/// `sum_by_mfn`).
pub(crate) fn schedule_from_decoded(
    events: &[DecodedScheduleEvent],
    horizon_end: Date,
) -> CashflowSchedule {
    let mut schedule = CashflowSchedule::new();

    for decoded in events {
        // `MemberDeceased` only affects recurring-stream truncation, which
        // is handled by the stream-state fold below; skip it here.
        let ScheduleEventKind::Cashflow(ev) = &decoded.kind else {
            continue;
        };
        if let Some((ym, flow)) = oneshot_flow(decoded.source_event, ev) {
            schedule.append(ym, flow);
        }
    }

    // Append per-month recurring-stream flows from the shared expansion.
    // `emit_windowed` sorts by `source_event` for run-to-run determinism
    // (FP-addition order in `sum_by_mfn`).
    let mut state = RecurringStreamState::new();
    for decoded in events {
        state.advance_decoded(decoded);
    }
    for occ in state.emit_windowed(None, None, horizon_end) {
        let (ym, flow) = occ.into_realized();
        schedule.append(ym, flow);
    }
    schedule
}

/// The one-shot flow a decoded cashflow event contributes (`*Observed` /
/// `*Planned`), or `None` for recurring-stream variants and the projection
/// no-ops. THE single one-shot construction point — [`schedule_from_decoded`]'s
/// first pass and the incremental
/// [`CashflowState::fold`](crate::state::CashflowState) both append exactly
/// this flow, so they can never disagree.
///
/// `TaxPaid` is the settlement of an already-computed liability (ADR 0042),
/// not a planning cashflow: the wealth debit it pairs with is carried by a
/// separate cash withdrawal. Folding it as income or expense here would
/// double-count, so the projection ignores it. A configured DI policy
/// (ADR 0070) is an administrative record, not a cashflow — likewise ignored.
/// `decode_schedule_event` filters both out, so neither reaches this match
/// from retained events; the `None` arm covers them for exhaustiveness.
pub(crate) fn oneshot_flow(
    source_event: EventId,
    ev: &CashflowEvent,
) -> Option<(YearMonth, RealizedCashflow)> {
    let (member, direction, amount, at, facets) = match ev {
        CashflowEvent::IncomeObserved {
            member,
            amount,
            at,
            facets,
            ..
        } => (*member, Direction::In, *amount, *at, facets),
        CashflowEvent::ExpenseObserved {
            payer,
            amount,
            at,
            facets,
            ..
        } => (*payer, Direction::Out, *amount, *at, facets),
        CashflowEvent::IncomePlanned {
            member,
            amount,
            planned_for,
            facets,
            ..
        } => (*member, Direction::In, *amount, *planned_for, facets),
        CashflowEvent::ExpensePlanned {
            payer,
            amount,
            planned_for,
            facets,
            ..
        } => (*payer, Direction::Out, *amount, *planned_for, facets),
        _ => return None,
    };
    Some((
        YearMonth::from_date(at),
        RealizedCashflow {
            source_event,
            member,
            direction,
            amount,
            facets: facets.clone(),
            // One-shot flows carry no aliveness precondition (projection
            // default — see the construction note on `RealizedCashflow`);
            // recurring streams carry their declared condition.
            condition: Condition::Always,
        },
    ))
}

/// Convert one recurring-stream [`Occurrence`] into the materialized
/// `IncomeObserved` the tax layer reads (`materialized:{source_event}` id,
/// `recurring_income` category, first-of-month date; the source stream's whole
/// `FacetBag` rides through unchanged). THE single conversion point shared by
/// the whole-path and year-scoped materializers, so the wealth leg and the tax
/// leg can never drift.
fn occurrence_to_income_observed(occ: Occurrence) -> CashflowEvent {
    // `at` day-of-month is not load-bearing for the year-bucketed tax
    // layer; the 1st of the occurrence month is a faithful, valid date.
    let at = Date::from_ymd(occ.at_ym.year(), occ.at_ym.month(), 1)
        .expect("YearMonth always yields a valid first-of-month date");
    CashflowEvent::IncomeObserved {
        id: SmolStr::new(format!("materialized:{}", occ.source_event)),
        category: SmolStr::new("recurring_income"),
        member: occ.member,
        amount: occ.amount,
        at,
        facets: occ.facets,
    }
}

/// Append the log's planned lump-sum income (`IncomePlanned`) as
/// `IncomeObserved`, optionally filtered to tax year `year` — the shared
/// second leg of [`recurring_and_planned_income_observed`] and its year-scoped
/// variant. Realized `IncomeObserved` are intentionally NOT included (already
/// in the log — re-emitting would double-count downstream).
fn planned_income_observed(log: &EventLog, year: Option<i32>, out: &mut Vec<CashflowEvent>) {
    for env in log.iter() {
        if env.variant == plan::codec::household::MEMBER_DECEASED_VARIANT {
            continue;
        }
        let Ok(ev) = crate::codec::decode(env) else {
            continue;
        };
        if let CashflowEvent::IncomePlanned {
            id,
            category,
            member,
            amount,
            planned_for,
            facets,
        } = ev
        {
            if let Some(y) = year {
                if planned_for.year() != y {
                    continue;
                }
            }
            out.push(CashflowEvent::IncomeObserved {
                id,
                category,
                member,
                amount,
                at: planned_for,
                facets,
            });
        }
    }
}

/// Materialize the log's `RecurringIncomeStarted` + `IncomePlanned`
/// streams into per-period `IncomeObserved` events for the TAX layer
/// (merrillfront-9zk.60). Reuses the same stream-expansion as
/// `schedule_from_log` (start/end/`Period`/growth/proration, plus
/// `MemberDeceased`/modify/stop handling via `expand_recurring_streams`)
/// so wealth and tax agree on income.
///
/// Does NOT re-emit already-realized `IncomeObserved` (those are in the
/// log already — re-emitting would double-count downstream) and does NOT
/// touch the frictionless wealth path (the returned events are consumed
/// entirely inside the tax projection; they are not appended to the
/// runner's path log).
///
/// The per-period `member`/`facets` are carried straight from the source
/// stream (already correct from `compile.rs::facets_for`), so the
/// materialized events land on the correct US/CA tax lines and route to
/// the correct member.
pub fn recurring_and_planned_income_observed(
    log: &EventLog,
    horizon_end: Date,
) -> Vec<CashflowEvent> {
    let mut out = Vec::new();

    // Recurring income: reuse the shared expansion; keep only inflows.
    for occ in expand_recurring_streams(log, horizon_end) {
        if occ.direction != Direction::In {
            continue;
        }
        out.push(occurrence_to_income_observed(occ));
    }

    // Planned lump-sum income: one-shot, carried straight through (every
    // year — no filter).
    planned_income_observed(log, None, &mut out);

    out
}

/// Year-scoped variant of [`recurring_and_planned_income_observed`]: emits only
/// the materialized `IncomeObserved` whose tax year (`at.year()`) is `year`,
/// with recurring streams expanded up to `horizon_end` (the settlement
/// cursor — December 1 on a normal year boundary, or the actual death date on
/// a mid-year terminal settlement, exactly as the un-scoped helper's
/// `horizon_end` argument).
///
/// The tax layer buckets income by `at.year()` and, at each settlement,
/// consumes a single year's return — so materializing the whole path every
/// settlement year is wasted work that grows the run quadratically in horizon
/// (merrillfront-pjan). This emits exactly the slice that year's settlement
/// reads. It is byte-identical to filtering
/// [`recurring_and_planned_income_observed`]`(log, horizon_end)`'s output to
/// `at.year() == year`: recurring occurrences are windowed at emission
/// (per-month amounts are segment-constant, so windowing changes nothing) and
/// share the same `horizon_end` upper bound; planned lump sums match the
/// un-scoped helper, which carries every `IncomePlanned` through regardless of
/// `horizon_end`, so the only filter is `planned_for.year() == year` (the
/// bucket the year-Y return would extract).
pub fn recurring_and_planned_income_observed_for_year(
    log: &EventLog,
    year: i32,
    horizon_end: Date,
) -> Vec<CashflowEvent> {
    // Recurring income for `year`: drive the shared fold + year-scoped emission.
    let mut state = RecurringStreamState::new();
    state.advance(log.iter());
    let mut out = state.materialize_year(year, horizon_end);

    // Planned lump-sum income for `year` only (the bucket the year-Y return
    // would extract).
    planned_income_observed(log, Some(year), &mut out);

    out
}

#[allow(clippy::too_many_arguments)]
fn start_stream(
    active: &mut HashMap<RecurringId, ActiveStream>,
    id: RecurringId,
    source_event: EventId,
    member: MemberId,
    direction: Direction,
    amount_per_period: Currency<USD>,
    start: Date,
    end: Option<Date>,
    facets: FacetBag,
    condition: Condition,
) {
    // Phase 2a: `Period::Monthly` is the only variant — `amount_per_period`
    // is already monthly. Non-monthly periods will land with whatever
    // consumer needs them.
    active.insert(
        id,
        ActiveStream {
            source_event,
            member,
            direction,
            facets,
            condition,
            segments: vec![StreamSegment {
                start_ym: YearMonth::from_date(start),
                end_inclusive: end.map(YearMonth::from_date),
                amount_per_month: amount_per_period,
                change: None,
            }],
        },
    );
}

fn modify_stream(
    active: &mut HashMap<RecurringId, ActiveStream>,
    id: RecurringId,
    change: &RecurringChange,
    at: Date,
) {
    // Modifications without a prior Start are silently ignored — same
    // skip-and-continue policy as the codec/projector throughout. A
    // proper validator would surface this as an error; the projector's
    // job is read-side and best-effort.
    let Some(stream) = active.get_mut(&id) else {
        return;
    };
    let at_ym = YearMonth::from_date(at);
    // A modification changes the amount from `at` forward, in date order:
    // it lands in the segment `at` falls in (the latest to start by then),
    // and every later segment is worked out again from it. A plan writes its
    // scheduled raises ahead, so a modification a run emits (a disability's
    // salary cut, its recovery, a forced move's rent) is usually dated before
    // the stream's last segment; it used to be dropped. Of two dated in the
    // same month, the one folded later applies after. Where nothing is
    // backdated this is the old fold: the change applies to the last
    // segment's amount.
    let Some(index) = stream.segments.iter().rposition(|s| s.start_ym <= at_ym) else {
        // Dated before the stream starts: nothing to change.
        return;
    };
    let segment = &mut stream.segments[index];
    // The cap the segment carried BEFORE this modification — the declared
    // stream end, a stop truncation, a death truncation, or the next
    // segment's start. A modification never moves it (la2k: discarding it
    // converted end-dated salaries into perpetual ones).
    let inherited_end = segment.end_inclusive;
    // Modification dated after the stream's cap: the stream is already over
    // (declared end passed, stopped, or member deceased) — do not resurrect
    // it with a new segment.
    if inherited_end.is_some_and(|end| end < at_ym) {
        return;
    }
    // Cap the segment one month before `at` (empty, and emitting nothing,
    // when it starts that month), and open one from `at` to its cap with the
    // change. Then work out each later segment's amount again, in turn.
    segment.end_inclusive = Some(at_ym.prev());
    stream.segments.insert(
        index + 1,
        StreamSegment {
            start_ym: at_ym,
            end_inclusive: inherited_end,
            amount_per_month: Currency::<USD>::zero(),
            change: Some(change.clone()),
        },
    );
    for k in index + 1..stream.segments.len() {
        let before = stream.segments[k - 1].amount_per_month;
        let segment = &mut stream.segments[k];
        if let Some(change) = &segment.change {
            segment.amount_per_month = apply_change(before, change);
        }
    }
}

fn stop_stream(active: &mut HashMap<RecurringId, ActiveStream>, id: RecurringId, at: Date) {
    let Some(stream) = active.get_mut(&id) else {
        return;
    };
    let stop_ym = YearMonth::from_date(at);
    // Truncate all segments at stop_ym.prev() (exclusive of stop_ym).
    // Drop any segments that start at or after stop_ym.
    stream.segments.retain(|s| s.start_ym < stop_ym);
    if let Some(last) = stream.segments.last_mut() {
        let new_end = stop_ym.prev();
        let cap = match last.end_inclusive {
            Some(existing) => existing.min(new_end),
            None => new_end,
        };
        last.end_inclusive = Some(cap);
    }
}

/// Apply a `RecurringChange` to a stream's current monthly amount — THE
/// amount algebra of the recurring-stream fold. `pub` (prv4) so the
/// income-seam live-salary projection in `sim` applies modifications with
/// byte-identical semantics to this projection (one algebra, two folds).
pub fn apply_change(current: Currency<USD>, change: &RecurringChange) -> Currency<USD> {
    match change {
        RecurringChange::AmountSet(c) => *c,
        RecurringChange::ScheduledScale(factor) => Currency::<USD>::new(
            current.amount() * Decimal::try_from(*factor).unwrap_or(Decimal::ONE),
        ),
        RecurringChange::AmountIncrease(c) => Currency::<USD>::new(current.amount() + c.amount()),
        RecurringChange::PercentIncrease(pct) => {
            // Multiplicative on Decimal — `pct` is f64, so route via
            // `Decimal::try_from(f64)`. Loss of precision is acceptable
            // here (preferences carry user-stated percentages; not a
            // money quantity).
            let factor = Decimal::try_from(1.0 + pct).unwrap_or(Decimal::ONE);
            Currency::<USD>::new(current.amount() * factor)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::codec::encode;
    use crate::event::{CashflowEvent, Period, RecurringChange, StopReason};
    use crate::facet::{CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet};
    use domain::currency::{Currency, USD};
    use domain::id::{EventId, MemberId, RecurringId};
    use domain::time::{Date, Timestamp};
    use events::{Actor, EventLog, SamplerId, SystemActor};
    use proptest::prelude::*;
    use rust_decimal::Decimal;

    fn date(y: i32, m: u32, d: u32) -> Date {
        Date::from_ymd(y, m, d).unwrap()
    }
    fn ts(d: Date) -> Timestamp {
        Timestamp::from_date(d)
    }
    fn actor() -> Actor {
        Actor::System(SystemActor::Sampler(SamplerId("test".into())))
    }
    fn money(n: i64) -> Currency<USD> {
        Currency::<USD>::new(Decimal::new(n * 100, 2))
    }
    fn member() -> MemberId {
        MemberId::new()
    }
    fn facet_bag(cat: CategoryFacet) -> FacetBag {
        let tax = match cat {
            CategoryFacet::Income => TaxFacet::EmploymentSalary,
            _ => TaxFacet::TaxFree,
        };
        FacetBag {
            category: cat,
            path_dependence: PathDependenceFacet::Independent,
            tax,
            social_insurance: crate::facet::SocialInsuranceFacet::None,
            currency: crate::facet::CurrencyFacet::Usd,
        }
    }
    fn append(log: &mut EventLog, ev: CashflowEvent, at: Date) {
        let env = encode(&ev, EventId::new(), ts(at), ts(at), actor());
        log.append(env).unwrap();
    }
    fn append_death(log: &mut EventLog, member: MemberId, at: Date) {
        use domain::id::HouseholdId;
        let ev = plan::HouseholdEvent::MemberDeceased {
            household: HouseholdId::new(),
            member,
            wealth_at_death: Currency::<USD>::new(Decimal::ZERO),
        };
        let env = plan::build_event(&ev, EventId::new(), ts(at), actor());
        log.append(env).unwrap();
    }

    /// pjan windowing lock: the year-scoped materializer must equal the
    /// whole-path materializer's output filtered to that tax year, for every
    /// year — across a multi-year recurring income stream plus a planned lump
    /// sum. Covers the recurring-stream emission window that the tax-optimize
    /// equivalence test (realized income only) does not.
    #[test]
    fn income_for_year_matches_whole_path_filtered() {
        let mut log = EventLog::in_memory();
        let m = member();
        append(
            &mut log,
            CashflowEvent::RecurringIncomeStarted {
                id: RecurringId::new(),
                category: "salary".into(),
                member: m,
                amount_per_period: money(5_000),
                period: Period::Monthly,
                start: date(2026, 1, 1),
                end: Some(date(2031, 12, 31)),
                facets: facet_bag(CategoryFacet::Income),
            },
            date(2026, 1, 1),
        );
        append(
            &mut log,
            CashflowEvent::IncomePlanned {
                id: "bonus".into(),
                category: "bonus".into(),
                member: m,
                amount: money(40_000),
                planned_for: date(2029, 3, 1),
                facets: facet_bag(CategoryFacet::Income),
            },
            date(2026, 1, 1),
        );

        let horizon = date(2031, 12, 1);
        let whole = recurring_and_planned_income_observed(&log, horizon);

        for year in 2026..=2031 {
            let scoped = recurring_and_planned_income_observed_for_year(&log, year, horizon);
            let mut want: Vec<_> = whole
                .iter()
                .filter(|ev| matches!(ev, CashflowEvent::IncomeObserved { at, .. } if at.year() == year))
                .cloned()
                .collect();
            let mut got = scoped.clone();
            // Order-insensitive compare (both are deterministic, but the
            // planned lump sum is appended after the recurring block in each).
            let key = |e: &CashflowEvent| match e {
                CashflowEvent::IncomeObserved { id, at, .. } => {
                    (id.to_string(), at.year(), at.month())
                }
                _ => unreachable!("materializer emits only IncomeObserved"),
            };
            want.sort_by_key(key);
            got.sort_by_key(key);
            assert_eq!(got, want, "year {year} materialized slice diverged");
        }
    }

    /// tmkt: a SHARED household expense (`AnyMemberAlive([a, b])`) survives
    /// the first member's death — the survivor keeps consuming — and stops
    /// at the LAST member's death. Pre-tmkt every expense died with its
    /// payer: on primary-first death the survivor consumed ~$0 for decades.
    #[test]
    fn shared_expense_survives_first_death_stops_at_last() {
        let mut log = EventLog::in_memory();
        let a = member();
        let b = member();
        append(
            &mut log,
            CashflowEvent::RecurringExpenseStarted {
                id: RecurringId::new(),
                category: "living_expenses".into(),
                payer: a,
                amount_per_period: money(5000),
                period: Period::Monthly,
                start: date(2026, 1, 1),
                end: Some(date(2080, 12, 31)),
                facets: facet_bag(CategoryFacet::Essential),
                condition: Condition::AnyMemberAlive(vec![a, b]),
            },
            date(2026, 1, 1),
        );
        append_death(&mut log, a, date(2030, 6, 15));
        let s = schedule_from_log(&log, date(2085, 1, 1));
        assert_eq!(
            s.flows_at(YearMonth::new(2030, 7).unwrap()).len(),
            1,
            "shared expense survives the payer's death while b lives"
        );
        assert_eq!(
            s.flows_at(YearMonth::new(2050, 1).unwrap()).len(),
            1,
            "survivor-phase consumption continues for decades"
        );

        // Second death extinguishes the condition.
        append_death(&mut log, b, date(2055, 3, 10));
        let s = schedule_from_log(&log, date(2085, 1, 1));
        assert_eq!(
            s.flows_at(YearMonth::new(2055, 2).unwrap()).len(),
            1,
            "still paying the month before the last death"
        );
        assert!(
            s.flows_at(YearMonth::new(2055, 3).unwrap()).is_empty(),
            "last death month stops the stream (stop_stream semantics)"
        );
        assert!(
            s.flows_at(YearMonth::new(2060, 1).unwrap()).is_empty(),
            "nothing after the last death"
        );
    }

    /// tmkt: a shared expense STARTED after the first death (but not the
    /// last) still pays; started after BOTH deaths it is truncated at the
    /// extinguishing (latest) death.
    #[test]
    fn shared_expense_started_after_deaths() {
        let mut log = EventLog::in_memory();
        let a = member();
        let b = member();
        append_death(&mut log, a, date(2028, 2, 15));
        append(
            &mut log,
            CashflowEvent::RecurringExpenseStarted {
                id: RecurringId::new(),
                category: "survivor_rent".into(),
                payer: a,
                amount_per_period: money(2000),
                period: Period::Monthly,
                start: date(2029, 1, 1),
                end: None,
                facets: facet_bag(CategoryFacet::Essential),
                condition: Condition::AnyMemberAlive(vec![a, b]),
            },
            date(2029, 1, 1),
        );
        let s = schedule_from_log(&log, date(2040, 1, 1));
        assert_eq!(
            s.flows_at(YearMonth::new(2030, 1).unwrap()).len(),
            1,
            "started after first death: survivor b still pays it"
        );

        append_death(&mut log, b, date(2031, 8, 20));
        append(
            &mut log,
            CashflowEvent::RecurringExpenseStarted {
                id: RecurringId::new(),
                category: "phantom".into(),
                payer: a,
                amount_per_period: money(1000),
                period: Period::Monthly,
                start: date(2032, 1, 1),
                end: None,
                facets: facet_bag(CategoryFacet::Essential),
                condition: Condition::AnyMemberAlive(vec![a, b]),
            },
            date(2032, 1, 1),
        );
        let s = schedule_from_log(&log, date(2040, 1, 1));
        assert!(
            s.flows_at(YearMonth::new(2032, 1).unwrap()).is_empty(),
            "started after BOTH deaths: never pays"
        );
        assert!(
            s.flows_at(YearMonth::new(2031, 8).unwrap()).is_empty(),
            "first stream stopped at last death"
        );
    }

    /// tmkt algebra completeness: `AllMembersAlive` stops at the FIRST
    /// listed death; `Always` is never death-stopped.
    #[test]
    fn all_members_alive_stops_at_first_death_always_never_stops() {
        let mut log = EventLog::in_memory();
        let a = member();
        let b = member();
        append(
            &mut log,
            CashflowEvent::RecurringExpenseStarted {
                id: RecurringId::new(),
                category: "couple_travel".into(),
                payer: a,
                amount_per_period: money(800),
                period: Period::Monthly,
                start: date(2026, 1, 1),
                end: None,
                facets: facet_bag(CategoryFacet::Discretionary),
                condition: Condition::AllMembersAlive(vec![a, b]),
            },
            date(2026, 1, 1),
        );
        append(
            &mut log,
            CashflowEvent::RecurringExpenseStarted {
                id: RecurringId::new(),
                category: "estate_admin".into(),
                payer: a,
                amount_per_period: money(100),
                period: Period::Monthly,
                start: date(2026, 1, 1),
                end: None,
                facets: facet_bag(CategoryFacet::Essential),
                condition: Condition::Always,
            },
            date(2026, 1, 1),
        );
        append_death(&mut log, b, date(2030, 4, 15));
        let s = schedule_from_log(&log, date(2040, 1, 1));
        let amounts_at = |y: i32, m: u32| -> Vec<Decimal> {
            s.flows_at(YearMonth::new(y, m).unwrap())
                .iter()
                .map(|f| f.amount.amount())
                .collect()
        };
        assert_eq!(
            amounts_at(2030, 3).len(),
            2,
            "both streams pay while both members live"
        );
        assert_eq!(
            amounts_at(2030, 4),
            vec![money(100).amount()],
            "couple-only stream stops at the FIRST death; Always survives"
        );
        assert_eq!(
            amounts_at(2039, 12),
            vec![money(100).amount()],
            "Always is never death-stopped"
        );
    }

    #[test]
    fn expense_stream_terminates_on_payer_death() {
        let mut log = EventLog::in_memory();
        let m = member();
        append(
            &mut log,
            CashflowEvent::RecurringExpenseStarted {
                id: RecurringId::new(),
                category: "gift".into(),
                payer: m,
                amount_per_period: money(100),
                period: Period::Monthly,
                start: date(2026, 1, 1),
                end: Some(date(2050, 12, 31)),
                condition: Condition::MemberAlive(m),
                facets: facet_bag(CategoryFacet::Discretionary),
            },
            date(2026, 1, 1),
        );
        append_death(&mut log, m, date(2030, 6, 15));

        let s = schedule_from_log(&log, date(2055, 1, 1));
        assert_eq!(
            s.flows_at(YearMonth::new(2029, 12).unwrap()).len(),
            1,
            "stream should still be active in 2029-12"
        );
        assert!(
            s.flows_at(YearMonth::new(2030, 7).unwrap()).is_empty(),
            "stream should have terminated after 2030-06; flows_at(2030-07) = {:?}",
            s.flows_at(YearMonth::new(2030, 7).unwrap())
        );
        assert!(
            s.flows_at(YearMonth::new(2040, 1).unwrap()).is_empty(),
            "stream should not realize in 2040 (long after death)"
        );
        assert!(
            s.flows_at(YearMonth::new(2030, 6).unwrap()).is_empty(),
            "death month should not realize (consistent with stop_stream semantics)"
        );
    }

    #[test]
    fn tax_paid_is_ignored_by_schedule_projection() {
        use crate::event::{TaxJurisdiction, TaxYear};
        let mut log = EventLog::in_memory();
        append(
            &mut log,
            CashflowEvent::TaxPaid {
                jurisdiction: TaxJurisdiction::Us,
                year: TaxYear(2026),
                amount: money(25_000),
                paid_at: date(2026, 12, 1),
            },
            date(2026, 12, 1),
        );
        let s = schedule_from_log(&log, date(2030, 1, 1));
        assert!(
            s.by_month.is_empty(),
            "TaxPaid must not produce a planning cashflow (neither income nor expense)"
        );
    }

    #[test]
    fn empty_log_yields_empty_schedule() {
        let log = EventLog::in_memory();
        let s = schedule_from_log(&log, date(2030, 1, 1));
        assert!(s.by_month.is_empty());
    }

    #[test]
    fn observed_income_lands_in_event_month() {
        let mut log = EventLog::in_memory();
        append(
            &mut log,
            CashflowEvent::IncomeObserved {
                id: "salary".into(),
                category: "wages".into(),
                member: member(),
                amount: money(5000),
                at: date(2026, 3, 15),
                facets: facet_bag(CategoryFacet::Income),
            },
            date(2026, 3, 15),
        );
        let s = schedule_from_log(&log, date(2030, 1, 1));
        let flows = s.flows_at(YearMonth::new(2026, 3).unwrap());
        assert_eq!(flows.len(), 1);
        assert_eq!(flows[0].direction, Direction::In);
        assert_eq!(flows[0].amount, money(5000));
    }

    #[test]
    fn observed_expense_yields_direction_out() {
        let mut log = EventLog::in_memory();
        append(
            &mut log,
            CashflowEvent::ExpenseObserved {
                id: "rent".into(),
                category: "housing".into(),
                payer: member(),
                amount: money(2000),
                at: date(2026, 3, 1),
                facets: facet_bag(CategoryFacet::Essential),
            },
            date(2026, 3, 1),
        );
        let s = schedule_from_log(&log, date(2030, 1, 1));
        let flows = s.flows_at(YearMonth::new(2026, 3).unwrap());
        assert_eq!(flows.len(), 1);
        assert_eq!(flows[0].direction, Direction::Out);
    }

    #[test]
    fn recurring_income_unfolds_to_horizon_when_no_end() {
        let mut log = EventLog::in_memory();
        append(
            &mut log,
            CashflowEvent::RecurringIncomeStarted {
                id: RecurringId::new(),
                category: "salary".into(),
                member: member(),
                amount_per_period: money(5000),
                period: Period::Monthly,
                start: date(2026, 1, 1),
                end: None,
                facets: facet_bag(CategoryFacet::Income),
            },
            date(2026, 1, 1),
        );
        let s = schedule_from_log(&log, date(2026, 6, 30));
        // Jan..Jun = 6 months
        for m in 1..=6 {
            let flows = s.flows_at(YearMonth::new(2026, m).unwrap());
            assert_eq!(flows.len(), 1, "month {m} should have 1 flow");
            assert_eq!(flows[0].amount, money(5000));
        }
        assert!(s.flows_at(YearMonth::new(2026, 7).unwrap()).is_empty());
    }

    #[test]
    fn recurring_income_respects_end_date() {
        let mut log = EventLog::in_memory();
        append(
            &mut log,
            CashflowEvent::RecurringIncomeStarted {
                id: RecurringId::new(),
                category: "salary".into(),
                member: member(),
                amount_per_period: money(5000),
                period: Period::Monthly,
                start: date(2026, 1, 1),
                end: Some(date(2026, 3, 1)),
                facets: facet_bag(CategoryFacet::Income),
            },
            date(2026, 1, 1),
        );
        let s = schedule_from_log(&log, date(2030, 1, 1));
        assert_eq!(s.flows_at(YearMonth::new(2026, 1).unwrap()).len(), 1);
        assert_eq!(s.flows_at(YearMonth::new(2026, 2).unwrap()).len(), 1);
        assert_eq!(
            s.flows_at(YearMonth::new(2026, 3).unwrap()).len(),
            1,
            "end_inclusive"
        );
        assert!(s.flows_at(YearMonth::new(2026, 4).unwrap()).is_empty());
    }

    #[test]
    fn recurring_income_modified_changes_amount_from_modification_month() {
        let mut log = EventLog::in_memory();
        let id = RecurringId::new();
        append(
            &mut log,
            CashflowEvent::RecurringIncomeStarted {
                id,
                category: "salary".into(),
                member: member(),
                amount_per_period: money(5000),
                period: Period::Monthly,
                start: date(2026, 1, 1),
                end: None,
                facets: facet_bag(CategoryFacet::Income),
            },
            date(2026, 1, 1),
        );
        append(
            &mut log,
            CashflowEvent::RecurringIncomeModified {
                id,
                change: RecurringChange::AmountSet(money(6000)),
                at: date(2026, 4, 1),
            },
            date(2026, 4, 1),
        );
        let s = schedule_from_log(&log, date(2026, 6, 30));
        assert_eq!(
            s.flows_at(YearMonth::new(2026, 3).unwrap())[0].amount,
            money(5000)
        );
        assert_eq!(
            s.flows_at(YearMonth::new(2026, 4).unwrap())[0].amount,
            money(6000),
            "modification month uses new amount"
        );
        assert_eq!(
            s.flows_at(YearMonth::new(2026, 5).unwrap())[0].amount,
            money(6000)
        );
    }

    /// la2k regression: a `Modified` dated AFTER an end-dated stream's declared
    /// end must not resurrect it. Pre-fix, the Less arm overwrote the declared
    /// cap with `at.prev()` and pushed an open-ended segment — one disability
    /// onset after `end_year` converted a 2047-ending salary into one paying to
    /// the horizon.
    #[test]
    fn modify_after_declared_end_does_not_resurrect_stream() {
        let mut log = EventLog::in_memory();
        let id = RecurringId::new();
        append(
            &mut log,
            CashflowEvent::RecurringIncomeStarted {
                id,
                category: "salary".into(),
                member: member(),
                amount_per_period: money(5000),
                period: Period::Monthly,
                start: date(2026, 1, 1),
                end: Some(date(2030, 12, 31)),
                facets: facet_bag(CategoryFacet::Income),
            },
            date(2026, 1, 1),
        );
        append(
            &mut log,
            CashflowEvent::RecurringIncomeModified {
                id,
                change: RecurringChange::PercentIncrease(-0.4),
                at: date(2033, 5, 1),
            },
            date(2033, 5, 1),
        );
        let s = schedule_from_log(&log, date(2100, 1, 1));
        assert_eq!(
            s.flows_at(YearMonth::new(2030, 12).unwrap())[0].amount,
            money(5000),
            "pre-end flows unchanged by a post-end modification"
        );
        assert!(
            s.flows_at(YearMonth::new(2031, 1).unwrap()).is_empty(),
            "declared end still caps the stream"
        );
        assert!(
            s.flows_at(YearMonth::new(2033, 5).unwrap()).is_empty(),
            "post-end modification must not restart the stream"
        );
        assert!(
            s.flows_at(YearMonth::new(2060, 1).unwrap()).is_empty(),
            "no phantom perpetual salary"
        );
    }

    /// la2k regression: a mid-stream `Modified` on an end-dated stream changes
    /// the amount from `at` forward but the new segment INHERITS the declared
    /// end cap. Pre-fix the new segment was pushed with `end_inclusive: None`.
    #[test]
    fn modify_mid_stream_inherits_declared_end_cap() {
        let mut log = EventLog::in_memory();
        let id = RecurringId::new();
        append(
            &mut log,
            CashflowEvent::RecurringIncomeStarted {
                id,
                category: "salary".into(),
                member: member(),
                amount_per_period: money(5000),
                period: Period::Monthly,
                start: date(2026, 1, 1),
                end: Some(date(2030, 12, 31)),
                facets: facet_bag(CategoryFacet::Income),
            },
            date(2026, 1, 1),
        );
        append(
            &mut log,
            CashflowEvent::RecurringIncomeModified {
                id,
                change: RecurringChange::AmountSet(money(3000)),
                at: date(2028, 6, 1),
            },
            date(2028, 6, 1),
        );
        let s = schedule_from_log(&log, date(2100, 1, 1));
        assert_eq!(
            s.flows_at(YearMonth::new(2028, 5).unwrap())[0].amount,
            money(5000)
        );
        assert_eq!(
            s.flows_at(YearMonth::new(2028, 6).unwrap())[0].amount,
            money(3000),
            "modification month uses new amount"
        );
        assert_eq!(
            s.flows_at(YearMonth::new(2030, 12).unwrap())[0].amount,
            money(3000),
            "new amount runs through the declared end"
        );
        assert!(
            s.flows_at(YearMonth::new(2031, 1).unwrap()).is_empty(),
            "modified segment inherits the declared end cap"
        );
        assert!(
            s.flows_at(YearMonth::new(2060, 1).unwrap()).is_empty(),
            "no phantom perpetual stream after a mid-stream modification"
        );
    }

    /// A modification dated before a later scheduled one (a disability's cut
    /// of a salary whose raises the plan wrote ahead) applies from its date
    /// on, and each later step applies to what it left: in date order, as if
    /// it had been folded in its place. A recovery then restores, and the
    /// raise after it applies on top. It used to be dropped.
    #[test]
    fn modify_before_a_later_step_applies_in_date_order() {
        let mut log = EventLog::in_memory();
        let id = RecurringId::new();
        append(
            &mut log,
            CashflowEvent::RecurringIncomeStarted {
                id,
                category: "salary".into(),
                member: member(),
                amount_per_period: money(5000),
                period: Period::Monthly,
                start: date(2026, 1, 1),
                end: Some(date(2030, 12, 31)),
                facets: facet_bag(CategoryFacet::Income),
            },
            date(2026, 1, 1),
        );
        for year in 2027..=2030 {
            append(
                &mut log,
                CashflowEvent::RecurringIncomeModified {
                    id,
                    change: RecurringChange::PercentIncrease(0.10),
                    at: date(year, 1, 1),
                },
                date(2026, 1, 1),
            );
        }
        append(
            &mut log,
            CashflowEvent::RecurringIncomeModified {
                id,
                change: RecurringChange::PercentIncrease(-0.4),
                at: date(2027, 6, 1),
            },
            date(2027, 6, 1),
        );
        append(
            &mut log,
            CashflowEvent::RecurringIncomeModified {
                id,
                change: RecurringChange::AmountSet(money(6000)),
                at: date(2028, 3, 1),
            },
            date(2028, 3, 1),
        );
        let s = schedule_from_log(&log, date(2100, 1, 1));
        let at = |y, m| s.flows_at(YearMonth::new(y, m).unwrap())[0].amount;
        assert_eq!(at(2027, 5), money(5500));
        assert_eq!(at(2027, 6), money(3300), "the cut applies from its month");
        assert_eq!(
            at(2028, 1),
            money(3630),
            "the next raise applies to the cut"
        );
        assert_eq!(at(2028, 3), money(6000), "the recovery restores");
        assert_eq!(
            at(2029, 1),
            money(6600),
            "and the raise after applies on top"
        );
        assert_eq!(at(2030, 12), money(7260));
        assert!(
            s.flows_at(YearMonth::new(2031, 1).unwrap()).is_empty(),
            "the declared end still caps the stream"
        );
    }

    /// A modification dated before the stream starts changes nothing.
    #[test]
    fn modify_before_the_stream_starts_is_ignored() {
        let mut log = EventLog::in_memory();
        let id = RecurringId::new();
        append(
            &mut log,
            CashflowEvent::RecurringIncomeStarted {
                id,
                category: "salary".into(),
                member: member(),
                amount_per_period: money(5000),
                period: Period::Monthly,
                start: date(2026, 1, 1),
                end: None,
                facets: facet_bag(CategoryFacet::Income),
            },
            date(2026, 1, 1),
        );
        append(
            &mut log,
            CashflowEvent::RecurringIncomeModified {
                id,
                change: RecurringChange::AmountSet(money(1)),
                at: date(2025, 6, 1),
            },
            date(2026, 1, 1),
        );
        let s = schedule_from_log(&log, date(2030, 1, 1));
        assert_eq!(
            s.flows_at(YearMonth::new(2026, 1).unwrap())[0].amount,
            money(5000)
        );
    }

    /// la2k regression: a `Modified` arriving after the member's death must not
    /// extend the death-truncated stream — the live sibling of the
    /// start-after-death stop check (a dead member's salary must stay dead).
    #[test]
    fn modify_after_member_death_stays_truncated() {
        let mut log = EventLog::in_memory();
        let id = RecurringId::new();
        let m = member();
        append(
            &mut log,
            CashflowEvent::RecurringIncomeStarted {
                id,
                category: "salary".into(),
                member: m,
                amount_per_period: money(5000),
                period: Period::Monthly,
                start: date(2026, 1, 1),
                end: None,
                facets: facet_bag(CategoryFacet::Income),
            },
            date(2026, 1, 1),
        );
        append_death(&mut log, m, date(2030, 6, 15));
        append(
            &mut log,
            CashflowEvent::RecurringIncomeModified {
                id,
                change: RecurringChange::AmountSet(money(5000)),
                at: date(2031, 2, 1),
            },
            date(2031, 2, 1),
        );
        let s = schedule_from_log(&log, date(2100, 1, 1));
        assert_eq!(
            s.flows_at(YearMonth::new(2030, 5).unwrap()).len(),
            1,
            "stream active before death"
        );
        assert!(
            s.flows_at(YearMonth::new(2030, 7).unwrap()).is_empty(),
            "death truncation holds"
        );
        assert!(
            s.flows_at(YearMonth::new(2031, 2).unwrap()).is_empty(),
            "post-death modification must not revive the stream"
        );
        assert!(
            s.flows_at(YearMonth::new(2060, 1).unwrap()).is_empty(),
            "no phantom income for a deceased member"
        );
    }

    /// la2k regression: a `Modified` arriving after a `Stopped` (e.g. a
    /// disability recovery landing after an unemployment separation) must not
    /// revive the stopped stream — pre-fix it would pay in parallel with the
    /// restarted replacement stream (double income).
    #[test]
    fn modify_after_stop_does_not_revive_stream() {
        let mut log = EventLog::in_memory();
        let id = RecurringId::new();
        append(
            &mut log,
            CashflowEvent::RecurringIncomeStarted {
                id,
                category: "salary".into(),
                member: member(),
                amount_per_period: money(5000),
                period: Period::Monthly,
                start: date(2026, 1, 1),
                end: None,
                facets: facet_bag(CategoryFacet::Income),
            },
            date(2026, 1, 1),
        );
        append(
            &mut log,
            CashflowEvent::RecurringIncomeStopped {
                id,
                at: date(2028, 4, 1),
                reason: StopReason::EmploymentEnded,
            },
            date(2028, 4, 1),
        );
        append(
            &mut log,
            CashflowEvent::RecurringIncomeModified {
                id,
                change: RecurringChange::AmountSet(money(6000)),
                at: date(2029, 1, 1),
            },
            date(2029, 1, 1),
        );
        let s = schedule_from_log(&log, date(2100, 1, 1));
        assert_eq!(s.flows_at(YearMonth::new(2028, 3).unwrap()).len(), 1);
        assert!(
            s.flows_at(YearMonth::new(2028, 4).unwrap()).is_empty(),
            "stop month excluded"
        );
        assert!(
            s.flows_at(YearMonth::new(2029, 1).unwrap()).is_empty(),
            "post-stop modification must not revive the stream"
        );
        assert!(
            s.flows_at(YearMonth::new(2060, 1).unwrap()).is_empty(),
            "no phantom parallel salary after stop + modify"
        );
    }

    #[test]
    fn recurring_income_stopped_truncates() {
        let mut log = EventLog::in_memory();
        let id = RecurringId::new();
        append(
            &mut log,
            CashflowEvent::RecurringIncomeStarted {
                id,
                category: "salary".into(),
                member: member(),
                amount_per_period: money(5000),
                period: Period::Monthly,
                start: date(2026, 1, 1),
                end: None,
                facets: facet_bag(CategoryFacet::Income),
            },
            date(2026, 1, 1),
        );
        append(
            &mut log,
            CashflowEvent::RecurringIncomeStopped {
                id,
                at: date(2026, 4, 1),
                reason: StopReason::UserDirected,
            },
            date(2026, 4, 1),
        );
        let s = schedule_from_log(&log, date(2030, 1, 1));
        assert_eq!(s.flows_at(YearMonth::new(2026, 3).unwrap()).len(), 1);
        assert!(
            s.flows_at(YearMonth::new(2026, 4).unwrap()).is_empty(),
            "stop month is excluded"
        );
        assert!(s.flows_at(YearMonth::new(2026, 5).unwrap()).is_empty());
    }

    #[test]
    fn two_streams_sum_in_same_month() {
        let mut log = EventLog::in_memory();
        append(
            &mut log,
            CashflowEvent::RecurringIncomeStarted {
                id: RecurringId::new(),
                category: "salary_a".into(),
                member: member(),
                amount_per_period: money(5000),
                period: Period::Monthly,
                start: date(2026, 1, 1),
                end: None,
                facets: facet_bag(CategoryFacet::Income),
            },
            date(2026, 1, 1),
        );
        append(
            &mut log,
            CashflowEvent::RecurringIncomeStarted {
                id: RecurringId::new(),
                category: "salary_b".into(),
                member: member(),
                amount_per_period: money(3000),
                period: Period::Monthly,
                start: date(2026, 1, 1),
                end: None,
                facets: facet_bag(CategoryFacet::Income),
            },
            date(2026, 1, 1),
        );
        let s = schedule_from_log(&log, date(2026, 2, 28));
        let flows = s.flows_at(YearMonth::new(2026, 1).unwrap());
        assert_eq!(flows.len(), 2);
        let total: Decimal = flows.iter().map(|f| f.amount.amount()).sum();
        assert_eq!(total, money(8000).amount());
    }

    #[test]
    fn category_facet_filtering_distinguishes_buckets() {
        let mut log = EventLog::in_memory();
        append(
            &mut log,
            CashflowEvent::ExpensePlanned {
                id: "rent".into(),
                category: "housing".into(),
                payer: member(),
                amount: money(2000),
                planned_for: date(2026, 1, 1),
                facets: facet_bag(CategoryFacet::Essential),
            },
            date(2026, 1, 1),
        );
        append(
            &mut log,
            CashflowEvent::ExpensePlanned {
                id: "dining".into(),
                category: "food".into(),
                payer: member(),
                amount: money(500),
                planned_for: date(2026, 1, 1),
                facets: facet_bag(CategoryFacet::Discretionary),
            },
            date(2026, 1, 1),
        );
        let s = schedule_from_log(&log, date(2030, 1, 1));
        let flows = s.flows_at(YearMonth::new(2026, 1).unwrap());
        let essentials: Vec<_> = flows
            .iter()
            .filter(|f| f.facets.has(CategoryFacet::Essential))
            .collect();
        let discretionary: Vec<_> = flows
            .iter()
            .filter(|f| f.facets.has(CategoryFacet::Discretionary))
            .collect();
        assert_eq!(essentials.len(), 1);
        assert_eq!(discretionary.len(), 1);
        assert_eq!(essentials[0].amount, money(2000));
        assert_eq!(discretionary[0].amount, money(500));
    }

    #[test]
    fn stream_started_after_member_death_realizes_nothing() {
        let mut log = EventLog::in_memory();
        let m = member();
        append_death(&mut log, m, date(2025, 1, 1));
        append(
            &mut log,
            CashflowEvent::RecurringExpenseStarted {
                id: RecurringId::new(),
                category: "gift".into(),
                payer: m,
                amount_per_period: money(100),
                period: Period::Monthly,
                start: date(2026, 1, 1),
                end: Some(date(2050, 12, 31)),
                condition: Condition::MemberAlive(m),
                facets: facet_bag(CategoryFacet::Discretionary),
            },
            date(2026, 1, 1),
        );

        let s = schedule_from_log(&log, date(2055, 1, 1));
        assert!(
            s.flows_at(YearMonth::new(2026, 1).unwrap()).is_empty(),
            "stream should not realize any month — member dead before start; got {:?}",
            s.flows_at(YearMonth::new(2026, 1).unwrap())
        );
        assert!(s.flows_at(YearMonth::new(2030, 1).unwrap()).is_empty());
    }

    #[test]
    fn income_stream_terminates_on_earner_death() {
        let mut log = EventLog::in_memory();
        let m = member();
        append(
            &mut log,
            CashflowEvent::RecurringIncomeStarted {
                id: RecurringId::new(),
                category: "salary".into(),
                member: m,
                amount_per_period: money(5000),
                period: Period::Monthly,
                start: date(2026, 1, 1),
                end: Some(date(2050, 12, 31)),
                facets: facet_bag(CategoryFacet::Income),
            },
            date(2026, 1, 1),
        );
        append_death(&mut log, m, date(2030, 6, 15));

        let s = schedule_from_log(&log, date(2055, 1, 1));
        assert_eq!(s.flows_at(YearMonth::new(2029, 12).unwrap()).len(), 1);
        assert!(s.flows_at(YearMonth::new(2030, 7).unwrap()).is_empty());
    }

    #[test]
    fn death_after_stream_end_is_noop() {
        let mut log = EventLog::in_memory();
        let m = member();
        append(
            &mut log,
            CashflowEvent::RecurringExpenseStarted {
                id: RecurringId::new(),
                category: "gift".into(),
                payer: m,
                amount_per_period: money(100),
                period: Period::Monthly,
                start: date(2026, 1, 1),
                end: Some(date(2030, 12, 31)),
                condition: Condition::MemberAlive(m),
                facets: facet_bag(CategoryFacet::Discretionary),
            },
            date(2026, 1, 1),
        );
        append_death(&mut log, m, date(2045, 1, 1));

        let s = schedule_from_log(&log, date(2055, 1, 1));
        assert_eq!(s.flows_at(YearMonth::new(2026, 1).unwrap()).len(), 1);
        assert_eq!(s.flows_at(YearMonth::new(2030, 12).unwrap()).len(), 1);
        assert!(
            s.flows_at(YearMonth::new(2031, 1).unwrap()).is_empty(),
            "after natural end"
        );
    }

    #[test]
    fn iteration_order_independence_for_death_then_start() {
        let m = member();
        let rid = RecurringId::new();

        let mut log_a = EventLog::in_memory();
        append(
            &mut log_a,
            CashflowEvent::RecurringExpenseStarted {
                id: rid,
                category: "gift".into(),
                payer: m,
                amount_per_period: money(100),
                period: Period::Monthly,
                start: date(2026, 1, 1),
                end: Some(date(2050, 12, 31)),
                condition: Condition::MemberAlive(m),
                facets: facet_bag(CategoryFacet::Discretionary),
            },
            date(2026, 1, 1),
        );
        append_death(&mut log_a, m, date(2030, 6, 15));

        let mut log_b = EventLog::in_memory();
        append_death(&mut log_b, m, date(2030, 6, 15));
        append(
            &mut log_b,
            CashflowEvent::RecurringExpenseStarted {
                id: rid,
                category: "gift".into(),
                payer: m,
                amount_per_period: money(100),
                period: Period::Monthly,
                start: date(2026, 1, 1),
                end: Some(date(2050, 12, 31)),
                condition: Condition::MemberAlive(m),
                facets: facet_bag(CategoryFacet::Discretionary),
            },
            date(2026, 1, 1),
        );

        let s_a = schedule_from_log(&log_a, date(2055, 1, 1));
        let s_b = schedule_from_log(&log_b, date(2055, 1, 1));

        for ym in [
            YearMonth::new(2026, 1).unwrap(),
            YearMonth::new(2029, 12).unwrap(),
            YearMonth::new(2030, 5).unwrap(),
            YearMonth::new(2030, 7).unwrap(),
            YearMonth::new(2040, 1).unwrap(),
        ] {
            assert_eq!(
                s_a.flows_at(ym).len(),
                s_b.flows_at(ym).len(),
                "flow count at {ym:?} differs between orderings (A={:?}, B={:?})",
                s_a.flows_at(ym),
                s_b.flows_at(ym),
            );
        }
    }

    #[test]
    fn death_of_unrelated_member_does_not_affect_stream() {
        let mut log = EventLog::in_memory();
        let m_x = member();
        let m_y = member();
        append(
            &mut log,
            CashflowEvent::RecurringExpenseStarted {
                id: RecurringId::new(),
                category: "gift".into(),
                payer: m_x,
                amount_per_period: money(100),
                period: Period::Monthly,
                start: date(2026, 1, 1),
                end: Some(date(2050, 12, 31)),
                condition: Condition::MemberAlive(m_x),
                facets: facet_bag(CategoryFacet::Discretionary),
            },
            date(2026, 1, 1),
        );
        append_death(&mut log, m_y, date(2030, 6, 15));

        let s = schedule_from_log(&log, date(2055, 1, 1));
        assert_eq!(
            s.flows_at(YearMonth::new(2031, 1).unwrap()).len(),
            1,
            "X's stream should be unaffected by Y's death"
        );
        assert_eq!(
            s.flows_at(YearMonth::new(2050, 12).unwrap()).len(),
            1,
            "X's stream should run to its natural end"
        );
    }

    #[test]
    fn materializes_recurring_and_planned_income_not_realized_gains() {
        let mut log = EventLog::in_memory();
        let m1 = member();
        let m2 = member();
        let horizon_end = date(2028, 12, 31);

        // (a) RecurringIncomeStarted salary, m1, EmploymentSalary facet,
        //     Monthly, 2026..2028. Encode the envelope explicitly so we can
        //     capture the source EventId for the anti-divergence assertion
        //     (both the materialized event id and the schedule's
        //     `source_event` derive from it).
        let salary_at = date(2026, 1, 1);
        let salary_event_id = EventId::new();
        let salary_env = encode(
            &CashflowEvent::RecurringIncomeStarted {
                id: RecurringId::new(),
                category: "salary".into(),
                member: m1,
                amount_per_period: money(5000),
                period: Period::Monthly,
                start: date(2026, 1, 1),
                end: Some(date(2028, 12, 31)),
                facets: facet_bag(CategoryFacet::Income),
            },
            salary_event_id,
            ts(salary_at),
            ts(salary_at),
            actor(),
        );
        log.append(salary_env).unwrap();
        let salary_materialized_id = SmolStr::new(format!("materialized:{salary_event_id}"));
        // (b) IncomePlanned lump sum, m2.
        append(
            &mut log,
            CashflowEvent::IncomePlanned {
                id: "bonus".into(),
                category: "bonus".into(),
                member: m2,
                amount: money(20_000),
                planned_for: date(2026, 6, 1),
                facets: facet_bag(CategoryFacet::Income),
            },
            date(2026, 6, 1),
        );
        // (c) realized-gain IncomeObserved (LTCG) — must NOT be re-materialized.
        let ltcg_id: SmolStr = "ltcg-2026".into();
        append(
            &mut log,
            CashflowEvent::IncomeObserved {
                id: ltcg_id.clone(),
                category: "realized_gain".into(),
                member: m1,
                amount: money(50_000),
                at: date(2026, 12, 31),
                facets: facet_bag(CategoryFacet::Income),
            },
            date(2026, 12, 31),
        );

        let out = recurring_and_planned_income_observed(&log, horizon_end);

        // All outputs are IncomeObserved.
        assert!(
            out.iter()
                .all(|e| matches!(e, CashflowEvent::IncomeObserved { .. })),
            "all materialized events must be IncomeObserved"
        );

        // The realized LTCG IncomeObserved is NOT re-materialized.
        assert!(
            !out.iter().any(|e| matches!(
                e,
                CashflowEvent::IncomeObserved { id, .. } if *id == ltcg_id
            )),
            "realized-gain IncomeObserved must be excluded (would double-count)"
        );

        // m1 salary present with EmploymentSalary facet.
        assert!(
            out.iter().any(|e| matches!(
                e,
                CashflowEvent::IncomeObserved { member, facets, .. }
                    if *member == m1 && facets.tax == TaxFacet::EmploymentSalary
            )),
            "m1 salary must be present with EmploymentSalary facet"
        );

        // m2 lump sum present.
        assert!(
            out.iter().any(|e| matches!(
                e,
                CashflowEvent::IncomeObserved { member, amount, .. }
                    if *member == m2 && *amount == money(20_000)
            )),
            "m2 lump sum must be present"
        );

        // Anti-divergence: the materialized salary stream per-year total ==
        // schedule_from_log's Direction::In total for that SAME recurring
        // stream, per year. Both sides are keyed on the stream's source
        // EventId so the realized LTCG (also m1, also Direction::In, but a
        // distinct one-shot event) is correctly excluded from each side.
        let sched = schedule_from_log(&log, horizon_end);
        for year in [2026, 2027, 2028] {
            let materialized: Decimal = out
                .iter()
                .filter_map(|e| match e {
                    CashflowEvent::IncomeObserved { id, amount, at, .. }
                        if *id == salary_materialized_id && at.year() == year =>
                    {
                        Some(amount.amount())
                    }
                    _ => None,
                })
                .sum();
            let scheduled: Decimal = sched
                .by_month
                .iter()
                .filter(|(ym, _)| ym.year() == year)
                .flat_map(|(_, flows)| flows.iter())
                .filter(|f| f.source_event == salary_event_id && f.direction == Direction::In)
                .map(|f| f.amount.amount())
                .sum();
            assert_eq!(
                materialized, scheduled,
                "anti-divergence: materialized salary for {year} ({materialized}) \
                 must equal schedule_from_log Direction::In total for the stream ({scheduled})"
            );
        }
    }

    /// 9zk.61: the income materializer copies the source stream's whole
    /// `FacetBag`, so a `social_insurance` regime set at compile time rides
    /// through to the materialized `IncomeObserved` the tax layer consumes.
    #[test]
    fn materializer_carries_social_insurance_facet() {
        use crate::facet::SocialInsuranceFacet;

        let mut log = EventLog::in_memory();
        let m = member();
        let se_facets = FacetBag {
            category: CategoryFacet::Income,
            path_dependence: PathDependenceFacet::Independent,
            tax: TaxFacet::SelfEmploymentNet,
            social_insurance: SocialInsuranceFacet::CaCppSelfEmployed,
            currency: crate::facet::CurrencyFacet::Usd,
        };
        append(
            &mut log,
            CashflowEvent::RecurringIncomeStarted {
                id: RecurringId::new(),
                category: "se_contract".into(),
                member: m,
                amount_per_period: money(5000),
                period: Period::Monthly,
                start: date(2026, 1, 1),
                end: Some(date(2026, 12, 31)),
                facets: se_facets,
            },
            date(2026, 1, 1),
        );

        let out = recurring_and_planned_income_observed(&log, date(2026, 12, 31));
        assert!(
            out.iter().any(|e| matches!(
                e,
                CashflowEvent::IncomeObserved { facets, .. }
                    if facets.social_insurance == SocialInsuranceFacet::CaCppSelfEmployed
            )),
            "materialized income must carry the CaCppSelfEmployed regime"
        );
    }

    #[test]
    fn modified_stream_caps_at_death() {
        let mut log = EventLog::in_memory();
        let m = member();
        let rid = RecurringId::new();
        append(
            &mut log,
            CashflowEvent::RecurringExpenseStarted {
                id: rid,
                category: "gift".into(),
                payer: m,
                amount_per_period: money(100),
                period: Period::Monthly,
                start: date(2026, 1, 1),
                end: Some(date(2050, 12, 31)),
                condition: Condition::MemberAlive(m),
                facets: facet_bag(CategoryFacet::Discretionary),
            },
            date(2026, 1, 1),
        );
        append(
            &mut log,
            CashflowEvent::RecurringExpenseModified {
                id: rid,
                change: RecurringChange::AmountSet(money(200)),
                at: date(2028, 1, 1),
            },
            date(2028, 1, 1),
        );
        append_death(&mut log, m, date(2030, 6, 15));

        let s = schedule_from_log(&log, date(2055, 1, 1));
        assert_eq!(
            s.flows_at(YearMonth::new(2027, 12).unwrap())[0].amount,
            money(100)
        );
        assert_eq!(
            s.flows_at(YearMonth::new(2029, 1).unwrap())[0].amount,
            money(200)
        );
        assert_eq!(
            s.flows_at(YearMonth::new(2030, 5).unwrap())[0].amount,
            money(200)
        );
        assert!(s.flows_at(YearMonth::new(2030, 6).unwrap()).is_empty());
        assert!(s.flows_at(YearMonth::new(2030, 7).unwrap()).is_empty());
    }

    // ---- q49a.1 incremental-advance equivalence ----

    /// One generated log event. Members are referenced by a small index into a
    /// shared pool so streams, modifications, stops and deaths can collide on
    /// the same member / recurring id (exercising start-after-death, mid-stream
    /// death, modify-then-stop, etc.).
    #[derive(Debug, Clone)]
    enum SpecEvent {
        StartIncome {
            rid: usize,
            member: usize,
            amount: i64,
            start: (i32, u32),
            end: Option<(i32, u32)>,
        },
        StartExpense {
            rid: usize,
            member: usize,
            amount: i64,
            start: (i32, u32),
            end: Option<(i32, u32)>,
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

    fn ym_strategy() -> impl Strategy<Value = (i32, u32)> {
        (2026i32..2034, 1u32..=12)
    }

    fn spec_event_strategy() -> impl Strategy<Value = SpecEvent> {
        prop_oneof![
            (
                0usize..6,
                0usize..3,
                1i64..10_000,
                ym_strategy(),
                proptest::option::of(ym_strategy())
            )
                .prop_map(|(rid, member, amount, start, end)| SpecEvent::StartIncome {
                    rid,
                    member,
                    amount,
                    start,
                    end
                }),
            (
                0usize..6,
                0usize..3,
                1i64..10_000,
                ym_strategy(),
                proptest::option::of(ym_strategy())
            )
                .prop_map(|(rid, member, amount, start, end)| {
                    SpecEvent::StartExpense {
                        rid,
                        member,
                        amount,
                        start,
                        end,
                    }
                }),
            (0usize..6, 1i64..10_000, ym_strategy())
                .prop_map(|(rid, amount, at)| SpecEvent::Modify { rid, amount, at }),
            (0usize..6, ym_strategy()).prop_map(|(rid, at)| SpecEvent::Stop { rid, at }),
            (0usize..3, ym_strategy()).prop_map(|(member, at)| SpecEvent::Death { member, at }),
        ]
    }

    /// Build a real `EventLog` from a generated spec. `rids`/`members` are pools
    /// so different `SpecEvent`s can share ids; the envelope `occurred_at`
    /// follows event order via `at` (or `start`), which is all the fold reads.
    fn build_log(spec: &[SpecEvent]) -> EventLog {
        let members: Vec<MemberId> = (0..3).map(|_| member()).collect();
        let rids: Vec<RecurringId> = (0..6).map(|_| RecurringId::new()).collect();
        let mut log = EventLog::in_memory();
        let mk = |(y, m): (i32, u32)| date(y, m, 1);
        let mk_end = |(y, m): (i32, u32)| {
            // Last day handling is irrelevant to YearMonth::from_date; use day 28.
            date(y, m, 28)
        };
        for ev in spec {
            match ev {
                SpecEvent::StartIncome {
                    rid,
                    member: mi,
                    amount,
                    start,
                    end,
                } => append(
                    &mut log,
                    CashflowEvent::RecurringIncomeStarted {
                        id: rids[*rid],
                        category: "salary".into(),
                        member: members[*mi],
                        amount_per_period: money(*amount),
                        period: Period::Monthly,
                        start: mk(*start),
                        end: end.map(mk_end),
                        facets: facet_bag(CategoryFacet::Income),
                    },
                    mk(*start),
                ),
                SpecEvent::StartExpense {
                    rid,
                    member: mi,
                    amount,
                    start,
                    end,
                } => append(
                    &mut log,
                    CashflowEvent::RecurringExpenseStarted {
                        id: rids[*rid],
                        category: "gift".into(),
                        payer: members[*mi],
                        amount_per_period: money(*amount),
                        period: Period::Monthly,
                        start: mk(*start),
                        end: end.map(mk_end),
                        condition: Condition::MemberAlive(members[*mi]),
                        facets: facet_bag(CategoryFacet::Discretionary),
                    },
                    mk(*start),
                ),
                SpecEvent::Modify { rid, amount, at } => append(
                    &mut log,
                    CashflowEvent::RecurringIncomeModified {
                        id: rids[*rid],
                        change: RecurringChange::AmountSet(money(*amount)),
                        at: mk(*at),
                    },
                    mk(*at),
                ),
                SpecEvent::Stop { rid, at } => append(
                    &mut log,
                    CashflowEvent::RecurringIncomeStopped {
                        id: rids[*rid],
                        at: mk(*at),
                        reason: StopReason::UserDirected,
                    },
                    mk(*at),
                ),
                SpecEvent::Death { member: mi, at } => {
                    append_death(&mut log, members[*mi], mk(*at))
                }
            }
        }
        log
    }

    /// Compare two states by their observable output (the private `ActiveStream`
    /// map can't be inspected directly), across both the unbounded whole-horizon
    /// emission and the year-scoped materialization for every covered year.
    fn assert_states_equivalent(a: &RecurringStreamState, b: &RecurringStreamState) {
        let horizon = date(2040, 1, 1);
        let occ_key = |o: &Occurrence| {
            (
                o.source_event,
                o.at_ym.year(),
                o.at_ym.month(),
                o.direction == Direction::In,
                o.amount.amount(),
                o.member,
            )
        };
        let mut oa: Vec<_> = a
            .emit_windowed(None, None, horizon)
            .iter()
            .map(occ_key)
            .collect();
        let mut ob: Vec<_> = b
            .emit_windowed(None, None, horizon)
            .iter()
            .map(occ_key)
            .collect();
        oa.sort();
        ob.sort();
        assert_eq!(oa, ob, "emit_windowed output diverged");

        for year in 2026..=2039 {
            let ya = a.materialize_year(year, horizon);
            let yb = b.materialize_year(year, horizon);
            assert_eq!(ya, yb, "materialize_year({year}) diverged");
        }
    }

    proptest! {
        /// q49a.1: incremental `advance` over arbitrary chunk boundaries produces
        /// the same state (observed via emission) as a one-shot
        /// `advance(log.iter())`. Covers start/modify/stop, mid-stream death,
        /// start-after-death, multi-year, multi-member.
        #[test]
        fn incremental_advance_matches_one_shot(
            spec in proptest::collection::vec(spec_event_strategy(), 0..24),
            // chunk sizes drive the random split points
            chunks in proptest::collection::vec(1usize..6, 1..24),
        ) {
            let log = build_log(&spec);
            let envs: Vec<EventEnvelope> = log.iter().cloned().collect();

            // One-shot.
            let mut one_shot = RecurringStreamState::new();
            one_shot.advance(envs.iter());

            // Incremental over the random chunk boundaries.
            let mut incremental = RecurringStreamState::new();
            let mut i = 0usize;
            let mut ci = 0usize;
            while i < envs.len() {
                let take = chunks[ci % chunks.len()].min(envs.len() - i);
                incremental.advance(envs[i..i + take].iter());
                i += take;
                ci += 1;
            }

            assert_states_equivalent(&one_shot, &incremental);
        }

        /// la2k cap algebra: across arbitrary start/modify/stop/death
        /// interleavings, (a) caps never extend — every emitted occurrence
        /// stays inside its source `Started`'s declared `[start, end]` window —
        /// and (b) death truncates — no occurrence for a member lands in or
        /// after the member's earliest death month. Would have caught both the
        /// end-cap-discard and the modify-after-death resurrection.
        #[test]
        fn occurrences_never_escape_declared_window_or_outlive_member(
            spec in proptest::collection::vec(spec_event_strategy(), 0..24),
        ) {
            // Keep only the first Death per member: the domain invariant is
            // exactly one MemberDeceased per member, and the fold's deceased
            // map is last-write-wins, so multi-death logs are out of scope.
            let mut seen_death = std::collections::HashSet::new();
            let spec: Vec<SpecEvent> = spec
                .into_iter()
                .filter(|e| match e {
                    SpecEvent::Death { member, .. } => seen_death.insert(*member),
                    _ => true,
                })
                .collect();
            let log = build_log(&spec);

            // Map each Started envelope id -> its declared window, and each
            // member -> earliest death month.
            let mut window_by_source: std::collections::HashMap<EventId, (YearMonth, Option<YearMonth>)> =
                std::collections::HashMap::new();
            let mut earliest_death: std::collections::HashMap<MemberId, YearMonth> =
                std::collections::HashMap::new();
            for env in log.iter() {
                if env.variant == plan::codec::household::MEMBER_DECEASED_VARIANT {
                    if let Ok(plan::HouseholdEvent::MemberDeceased { member, .. }) =
                        plan::codec::household::decode(env)
                    {
                        let ym = YearMonth::from_date(env.occurred_at.date());
                        earliest_death
                            .entry(member)
                            .and_modify(|e| { if ym < *e { *e = ym; } })
                            .or_insert(ym);
                    }
                    continue;
                }
                match crate::codec::decode(env) {
                    Ok(CashflowEvent::RecurringIncomeStarted { start, end, .. })
                    | Ok(CashflowEvent::RecurringExpenseStarted { start, end, .. }) => {
                        window_by_source.insert(
                            env.id,
                            (YearMonth::from_date(start), end.map(YearMonth::from_date)),
                        );
                    }
                    _ => {}
                }
            }

            let mut state = RecurringStreamState::new();
            state.advance(log.iter());
            for occ in state.emit_windowed(None, None, date(2045, 1, 1)) {
                let (start_ym, end_ym) = window_by_source[&occ.source_event];
                prop_assert!(
                    occ.at_ym >= start_ym,
                    "occurrence {:?} precedes its declared start {start_ym:?}",
                    occ.at_ym
                );
                if let Some(end_ym) = end_ym {
                    prop_assert!(
                        occ.at_ym <= end_ym,
                        "cap extended: occurrence {:?} escapes declared end {end_ym:?}",
                        occ.at_ym
                    );
                }
                if let Some(&death_ym) = earliest_death.get(&occ.member) {
                    prop_assert!(
                        occ.at_ym < death_ym,
                        "occurrence {:?} outlives member death {death_ym:?}",
                        occ.at_ym
                    );
                }
            }
        }
    }
}
