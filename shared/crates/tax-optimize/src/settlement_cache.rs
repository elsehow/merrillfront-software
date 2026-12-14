//! `SettlementProjectionCache` — the per-path, incremental form of
//! [`crate::per_member_returns_for_year`] (epic merrillfront-q49a, task q49a.2).
//!
//! The debit's per-December settlement used to re-fold the WHOLE path-so-far
//! log every settlement turn (`per_member_returns_for_year` decodes + scans
//! `log.iter()` each call). On a ~700-turn monthly path that is O(Y) per
//! settlement and O(Y²) over the whole horizon (ly6/merrillfront-60h2). This
//! cache replaces that with ONE incremental cursor advance: each settlement
//! consumes only the log envelopes appended since the previous settlement,
//! folding them into long-lived projections.
//!
//! Correctness rests on `TaxReturnProjection::observe` bucketing by
//! `at.year()` and the recurring fold being order-preserving + amount-
//! path-independent (see [`cashflow::projection::RecurringStreamState`]): a
//! cumulative observe-then-extract-year-Y is byte-identical to the year-scoped
//! whole-log fold the rewriter used before. The pjan equivalence test
//! (`returns.rs::per_member_returns_for_year_matches_whole_log_extraction`) is
//! the behavioral spec this cache reproduces incrementally.
//!
//! Pure-functional flavor: the cache is plain accumulating state, no I/O, no
//! clock, no globals; it is constructed fresh per MC path by the rewriter so
//! nothing leaks across paths.

use crate::nominal_cache::{IncomeValuations, NominalCacheError};
use cashflow::event::CashflowEvent;
use cashflow::projection::RecurringStreamState;
use domain::currency::{CAD, Currency, ExchangeRate, USD};
use domain::id::MemberId;
use domain::time::{Date, Timestamp};
use events::EventLog;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use tax::annual::{AnnualReturn, Jurisdiction, TaxYear};
use tax::engine::native::Observation;
use tax::projection::TaxReturnProjection;

type AnnualReturns = (AnnualReturn<USD>, BTreeMap<MemberId, AnnualReturn<CAD>>);
type NativeRows = BTreeMap<i32, Arc<Vec<Observation>>>;

struct PreparedObservation {
    event: CashflowEvent,
    rate: Option<ExchangeRate<CAD, USD>>,
}

/// Incremental per-path settlement projection state. Mirrors the
/// `(US joint, per-member CA)` assembly of
/// [`crate::per_member_returns_for_year`], but accumulated across the path
/// rather than re-folded each settlement.
#[derive(Clone)]
pub(crate) struct SettlementProjectionCache {
    /// Both modes use the same annual buckets/member routing. The public
    /// nominal wrapper exposes typed nominal returns, preventing unit mixing.
    nominal: bool,
    /// Log index already consumed. The path log is append-only, so a plain
    /// index over `log.iter()` is a stable cursor.
    cursor: usize,
    /// The joint (MFJ) US projection — observes every member's income.
    us_proj: TaxReturnProjection<USD>,
    /// Per-member CA projections (ITA §70(5) returns are per-individual,
    /// ADR 0045 §3). Seeded with the bank members at construction; further
    /// members are lazily inserted the first time an event names them.
    ca_per_member: BTreeMap<MemberId, TaxReturnProjection<CAD>>,
    /// The incremental recurring/planned-stream fold (q49a.1). Advanced with
    /// each batch of newly-consumed envelopes; materialized per settling year.
    recurring: RecurringStreamState,
    /// The last tax year materialized via [`RecurringStreamState::materialize_year`].
    /// Guards the once-per-year recurring materialization (see `settle_year`).
    last_materialized_year: Option<i32>,
    last_materialized_cutoff: Option<Date>,
    /// New recorded facts attributed to already assembled years. Scheduling
    /// changes still fail closed; consumers must replay assessed carryforwards.
    revised_years: BTreeSet<i32>,
    /// The bank-member seed — the member set the per-member CA return set must
    /// always be a superset of (a banked member with no income still files a
    /// zero-income CA return). Used by the extract filter.
    bank_members: BTreeSet<MemberId>,
    /// The CAD→USD income-entry rate (bead 2i73 / ADR 0054). Defaults to
    /// `pinned_cad_usd()`; the rewriter sets the path-realized rate via
    /// [`Self::set_fx_rate`] each settlement turn so the income-entry USD→CAD
    /// conversion matches the treaty/FTC seam's rate (closing the two-rate
    /// mistranslation). Applied to every US/CA projection — at `new()`, on
    /// lazy CA creation in `observe`, and re-stamped onto the long-lived
    /// projections in `set_fx_rate`.
    fx_cad_to_usd_rate: ExchangeRate<CAD, USD>,
    /// The LAST `HouseholdEvent::MemberDeceased` observed during the cursor
    /// advance, as `(occurred_at, member)` — the terminal death. Folded into
    /// the same incremental advance that consumes cashflow envelopes, so the
    /// rewriter no longer rescans the whole log via [`crate::last_death`]
    /// (q49a.3 — kills the 4th O(Y²) pass). Deaths are appended in chronological
    /// order, so the last one seen wins, matching `last_death`'s `.last()`.
    latest_death: Option<(Timestamp, MemberId)>,
    /// Entry-rate receipts allow forecast-only replacement without changing
    /// the FX basis of income already observed by the live tax ledger.
    planned_income: Vec<(CashflowEvent, ExchangeRate<CAD, USD>)>,
    /// Source-dated rows for the nominal assembler's optional native assessment.
    native_observations: Option<NativeRows>,
}

impl SettlementProjectionCache {
    /// A fresh cache seeded with the loss-bank members. `us_proj` is the
    /// MFJ-joint US projection; `ca_per_member` is pre-populated with one
    /// member-scoped CA projection per bank member (so the superset invariant
    /// holds even for a banked member with no income on this path).
    pub(crate) fn new(bank_members: BTreeSet<MemberId>) -> Self {
        // Default income-entry rate is the pinned constant (byte-identical to
        // v2.0.0); the rewriter overrides it per settlement via `set_fx_rate`.
        let fx_cad_to_usd_rate = tax::fx::pinned_cad_usd();
        let ca_per_member = bank_members
            .iter()
            .map(|m| {
                (
                    *m,
                    TaxReturnProjection::<CAD>::new_for_member(Jurisdiction::Ca, *m)
                        .with_fx_rate(fx_cad_to_usd_rate),
                )
            })
            .collect();
        Self {
            nominal: false,
            cursor: 0,
            us_proj: TaxReturnProjection::<USD>::new(Jurisdiction::Us)
                .with_fx_rate(fx_cad_to_usd_rate),
            ca_per_member,
            recurring: RecurringStreamState::new(),
            last_materialized_year: None,
            last_materialized_cutoff: None,
            revised_years: BTreeSet::new(),
            bank_members,
            latest_death: None,
            planned_income: Vec::new(),
            native_observations: None,
            fx_cad_to_usd_rate,
        }
    }

    pub(crate) fn new_nominal(bank_members: BTreeSet<MemberId>) -> Self {
        Self {
            nominal: true,
            ..Self::new(bank_members)
        }
    }

    fn prepare(
        &self,
        event: CashflowEvent,
        source: Option<cashflow::accounting::AccountingValuation>,
        prices: Option<&IncomeValuations>,
    ) -> Result<PreparedObservation, NominalCacheError> {
        if !self.nominal || matches!(event, CashflowEvent::TaxYearOpening { .. }) {
            return Ok(PreparedObservation { event, rate: None });
        }
        let CashflowEvent::IncomeObserved { id, at, facets, .. } = &event else {
            unreachable!("only income/opening facts enter annual return projection")
        };
        let (valuation, index) = if let Some(source) = source {
            (source, source.usd_price_level())
        } else if facets.category == cashflow::CategoryFacet::TaxObservation {
            return Err(NominalCacheError::MissingSourceValuation(id.to_string()));
        } else {
            let occurrence = *prices
                .and_then(|prices| prices.get(&cashflow::YearMonth::from_date(*at)))
                .ok_or(NominalCacheError::MissingIncomeValuation(*at))?;
            (occurrence.accounting(), occurrence.index(facets))
        };
        Ok(PreparedObservation {
            event: tax::numeraire::nominal_observation(
                &event,
                tax::numeraire::PriceLevel::new(index).unwrap(),
            ),
            rate: Some(ExchangeRate::new(
                valuation.cad_to_usd(),
                Timestamp::from_date(*at),
            )),
        })
    }

    fn observe_prepared(&mut self, observation: PreparedObservation) {
        if let Some(native) = &mut self.native_observations {
            let year = match &observation.event {
                CashflowEvent::IncomeObserved { at, .. } => at.year(),
                CashflowEvent::TaxYearOpening { as_of, .. } => as_of.year(),
                _ => unreachable!("only prepared tax observations"),
            };
            Arc::make_mut(native.entry(year).or_default()).push(Observation {
                event: observation.event.clone(),
                usd_per_cad: observation.rate.map(|rate| rate.rate()),
            });
        }
        if let Some(rate) = observation.rate {
            self.set_fx_rate(rate);
        }
        self.observe(&observation.event);
    }

    pub(crate) fn record_native_observations(&mut self) -> Result<(), &'static str> {
        if !self.nominal || self.cursor > 0 || self.last_materialized_year.is_some() {
            return Err("native recording requires a fresh nominal cache");
        }
        self.native_observations = Some(BTreeMap::new());
        Ok(())
    }

    pub(crate) fn records_native_observations(&self) -> bool {
        self.native_observations.is_some()
    }

    pub(crate) fn native_observations(
        &self,
        year: i32,
    ) -> Result<&[Observation], NominalCacheError> {
        if self.last_materialized_year < Some(year) {
            return Err(NominalCacheError::MissingNativeObservations);
        }
        self.native_observations
            .as_ref()
            .map(|native| native.get(&year).map_or(&[][..], |rows| rows.as_slice()))
            .ok_or(NominalCacheError::MissingNativeObservations)
    }

    /// Set the path-realized CAD→USD income-entry rate (bead 2i73 / ADR 0054)
    /// and re-stamp it onto every long-lived projection (the joint US + each
    /// per-member CA). The rewriter calls this each settlement turn, derived
    /// from the path's `SYNTH_CADUSD` level, BEFORE `advance`/`settle_year`, so
    /// the income-entry USD→CAD conversion matches the treaty/FTC seam's rate.
    /// Re-stamping the existing projections is sound because the conversion is
    /// applied at `observe` time (not stored pre-converted on the projection's
    /// own state beyond the year buckets it already holds): on a constant-FX
    /// path — the debit==report regime — every call sets the same value, so the
    /// already-bucketed amounts and any future observe agree. (A path whose FX
    /// level moves across years is out of the debit==report invariant's scope;
    /// see `settlement_rewriter.rs`.) `pinned_cad_usd()` reproduces the default.
    pub(crate) fn set_fx_rate(&mut self, rate: ExchangeRate<CAD, USD>) {
        self.fx_cad_to_usd_rate = rate;
        self.us_proj.set_fx_rate(rate);
        for proj in self.ca_per_member.values_mut() {
            proj.set_fx_rate(rate);
        }
    }

    /// The bank-member seed this cache was constructed with — the superset the
    /// per-member CA return set is always filtered against. Test-only accessor
    /// (the rewriter verifies its cache recorded the seed); the production path
    /// reads `bank_members` directly inside `settle_year`.
    #[cfg(test)]
    pub(crate) fn bank_members(&self) -> &BTreeSet<MemberId> {
        &self.bank_members
    }

    /// Observe an `IncomeObserved`-shaped event into both the joint US
    /// projection and the owning member's CA projection, lazily creating that
    /// member's CA projection BEFORE the observe. A member-scoped projection
    /// no-ops events for other members, so observing only the owning member's
    /// CA projection is equivalent to observing into every member's projection
    /// (as the old whole-set fold did) — but without the O(members) inner loop.
    fn observe(&mut self, ev: &CashflowEvent) {
        self.us_proj.observe(ev);
        for member in crate::returns::tax_members(ev) {
            // Lazily-created CA projections inherit the cache's current
            // income-entry FX rate (bead 2i73) so a member first seen mid-path
            // converts at the same rate as the seeded members.
            let rate = self.fx_cad_to_usd_rate;
            let proj = self.ca_per_member.entry(member).or_insert_with(|| {
                TaxReturnProjection::<CAD>::new_for_member(Jurisdiction::Ca, member)
                    .with_fx_rate(rate)
            });
            proj.observe(ev);
        }
    }

    /// Advance the cache to `log.len()` and extract the settlement returns for
    /// tax `year` (recurring streams materialized up to `horizon_end`).
    ///
    /// Byte-identical to
    /// `crate::per_member_returns_for_year(log, year, horizon_end, bank_members)`
    /// followed by the rewriter's old extraction (US `return_for_year(year)`
    /// plus the per-member CA returns filtered to non-empty-year-Y ∪ bank), but
    /// O(Δlog) per call instead of O(log).
    ///
    /// ## The terminal-same-year materialize guard
    /// Settlements fire on consecutive December turns plus, possibly, a
    /// terminal (last-death) turn. A terminal turn can land in the SAME tax
    /// year as that year's December settlement (e.g. a December death after the
    /// December boundary already settled, or a terminal settlement re-entered).
    /// The recurring streams for `year` were already materialized on the first
    /// settlement of that year, so re-materializing would DOUBLE the year's
    /// recurring income. The `last_materialized_year < Some(year)` guard makes
    /// the materialization fire exactly once per year: equal-year → skip. The
    /// cursor advance below is independently idempotent across a same-year
    /// re-entry (no new envelopes → nothing observed), so the extracted return
    /// is stable.
    /// Advance the cursor over the newly-appended envelopes (append-only log →
    /// plain index), folding each into the long-lived projections + recurring
    /// fold and detecting the terminal death.
    ///
    /// Idempotent: with the cursor already at `log.len()` there are no new
    /// envelopes, so a second call is a no-op. The rewriter calls this BEFORE
    /// reading [`Self::latest_death`] (so `latest_death` is current as of
    /// `log.len()`); `settle_year` re-calls it (harmlessly) at its top so it
    /// stays self-contained.
    pub(crate) fn advance(&mut self, log: &EventLog) {
        assert!(
            !self.nominal,
            "nominal cache requires explicit income valuations"
        );
        self.advance_with_prices(log, None)
            .expect("legacy projection is infallible");
    }

    pub(crate) fn advance_with_prices(
        &mut self,
        log: &EventLog,
        prices: Option<&IncomeValuations>,
    ) -> Result<(), NominalCacheError> {
        assert_eq!(
            self.nominal,
            prices.is_some(),
            "annual projection unit mismatch"
        );
        if self.cursor == log.len() {
            return Ok(());
        }
        let new_envs: Vec<_> = log.iter().skip(self.cursor).collect();
        // Reuse each validated decode in the shared schedule fold. Stage its
        // small recurring state so a later invalid valuation cannot advance it.
        let mut recurring = self.recurring.clone();
        let mut observations = Vec::new();
        let mut planned = Vec::new();
        let mut latest_death = self.latest_death;
        // Validate the whole batch before advancing the cursor or posting a
        // line. A missing valuation must not double-post a prefix on retry.
        for env in &new_envs {
            if env.variant == plan::codec::household::MEMBER_DECEASED_VARIANT {
                if let Ok(plan::HouseholdEvent::MemberDeceased { member, .. }) =
                    plan::codec::household::decode(env)
                {
                    if self.nominal && self.last_materialized_year >= Some(env.occurred_at.year()) {
                        return Err(NominalCacheError::HistoricalScheduleChanged);
                    }
                    latest_death = Some((env.occurred_at, member));
                    recurring.observe_death(member, env.occurred_at.date());
                }
                continue;
            }
            let (event, valuation) = match cashflow::codec::decode_with_valuation(env) {
                Ok(decoded) => decoded,
                Err(error) if self.nominal && env.variant.starts_with("CashflowEvent::") => {
                    return Err(NominalCacheError::InvalidObservation(error.to_string()));
                }
                Err(_) => continue,
            };
            if self.nominal {
                let changed_at = match &event {
                    CashflowEvent::IncomePlanned { planned_for, .. } => Some(*planned_for),
                    CashflowEvent::RecurringIncomeStarted { start, .. } => Some(*start),
                    CashflowEvent::RecurringIncomeModified { at, .. }
                    | CashflowEvent::RecurringIncomeStopped { at, .. } => Some(*at),
                    _ => None,
                };
                if changed_at.is_some_and(|at| self.last_materialized_year >= Some(at.year())) {
                    return Err(NominalCacheError::HistoricalScheduleChanged);
                }
            }
            recurring.observe_cashflow(env.id, &event);
            match event {
                CashflowEvent::IncomeObserved { .. } | CashflowEvent::TaxYearOpening { .. } => {
                    observations.push(self.prepare(event, valuation, prices)?);
                }
                CashflowEvent::IncomePlanned {
                    id,
                    category,
                    member,
                    amount,
                    planned_for,
                    facets,
                } => {
                    let event = CashflowEvent::IncomeObserved {
                        id,
                        category,
                        member,
                        amount,
                        at: planned_for,
                        facets,
                    };
                    // Nominal scheduled amounts cannot enter annual totals
                    // until their occurrence-month valuation is supplied.
                    if !self.nominal {
                        observations.push(self.prepare(event.clone(), None, prices)?);
                    }
                    planned.push((event, self.fx_cad_to_usd_rate));
                }
                _ => {}
            }
        }
        self.recurring = recurring;
        for observation in observations {
            if self.nominal {
                let year = match &observation.event {
                    CashflowEvent::IncomeObserved { at, .. } => at.year(),
                    CashflowEvent::TaxYearOpening { as_of, .. } => as_of.year(),
                    _ => unreachable!("only prepared tax observations"),
                };
                if self.last_materialized_year >= Some(year) {
                    self.revised_years.insert(year);
                }
            }
            self.observe_prepared(observation);
        }
        self.planned_income.extend(planned);
        self.latest_death = latest_death;
        self.cursor = log.len();
        Ok(())
    }

    pub(crate) fn take_revised_years(&mut self) -> BTreeSet<i32> {
        std::mem::take(&mut self.revised_years)
    }

    pub(crate) fn revised_years(&self) -> &BTreeSet<i32> {
        &self.revised_years
    }

    /// The terminal death `(occurred_at, member)` observed up to the current
    /// cursor, or `None`. Equal to `crate::last_death(log)` once the cache has
    /// been advanced to `log.len()` (q49a.3). Read by the rewriter to gate the
    /// last-death terminal settlement without rescanning the log.
    pub(crate) fn latest_death(&self) -> Option<(Timestamp, MemberId)> {
        self.latest_death
    }

    pub(crate) fn validate_nominal_forecast(
        &self,
        source: &EventLog,
        now: Date,
    ) -> Result<(), NominalCacheError> {
        if self.last_materialized_year >= Some(now.year()) {
            return Err(NominalCacheError::AssembledForecast);
        }
        for env in source
            .iter()
            .filter(|env| env.variant.starts_with("CashflowEvent::"))
        {
            cashflow::codec::decode_with_valuation(env)
                .map_err(|error| NominalCacheError::InvalidObservation(error.to_string()))?;
        }
        Ok(())
    }

    /// Replace only the forecast's declared streams. Actual income and its
    /// entry-time FX remain in the cloned projection; loss banks are untouched.
    pub(crate) fn replace_forecast_streams(
        &mut self,
        _actual: &EventLog,
        source: &EventLog,
        now: Date,
    ) {
        self.recurring = RecurringStreamState::new();
        self.recurring.advance(source.iter());
        if self.nominal {
            self.planned_income.retain(
                |(event, _)| matches!(event, CashflowEvent::IncomeObserved { at, .. } if *at < now),
            );
            for env in source.iter() {
                if let Ok(CashflowEvent::IncomePlanned {
                    id,
                    category,
                    member,
                    amount,
                    planned_for,
                    facets,
                }) = cashflow::codec::decode(env)
                    && planned_for >= now
                {
                    self.planned_income.push((
                        CashflowEvent::IncomeObserved {
                            id,
                            category,
                            member,
                            amount,
                            at: planned_for,
                            facets,
                        },
                        self.fx_cad_to_usd_rate,
                    ));
                }
            }
            return;
        }
        let current_rate = self.fx_cad_to_usd_rate;
        for (mut event, entry_rate) in self.planned_income.clone() {
            if let CashflowEvent::IncomeObserved { amount, at, .. } = &mut event
                && *at >= now
            {
                *amount = Currency::new(-amount.amount());
                self.set_fx_rate(entry_rate);
                self.observe(&event);
            }
        }
        self.set_fx_rate(current_rate);
        for env in source.iter() {
            if let Ok(CashflowEvent::IncomePlanned {
                id,
                category,
                member,
                amount,
                planned_for,
                facets,
            }) = cashflow::codec::decode(env)
                && planned_for >= now
            {
                self.observe(&CashflowEvent::IncomeObserved {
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

    pub(crate) fn settle_year(
        &mut self,
        log: &EventLog,
        year: i32,
        horizon_end: Date,
    ) -> (AnnualReturn<USD>, BTreeMap<MemberId, AnnualReturn<CAD>>) {
        assert!(
            !self.nominal,
            "use nominal return wrapper for nominal assembly"
        );
        self.assemble_year(log, year, horizon_end, None)
            .expect("legacy projection is infallible")
    }

    pub(crate) fn assemble_year(
        &mut self,
        log: &EventLog,
        year: i32,
        horizon_end: Date,
        prices: Option<&IncomeValuations>,
    ) -> Result<AnnualReturns, NominalCacheError> {
        let cutoff = horizon_end.min(
            Date::from_ymd(year, 12, 31).map_err(|_| NominalCacheError::InvalidAssemblyOrder)?,
        );
        if self.nominal
            && (cutoff.year() != year
                || self.last_materialized_year > Some(year)
                || (self.last_materialized_year == Some(year)
                    && self.last_materialized_cutoff != Some(cutoff)))
        {
            return Err(NominalCacheError::InvalidAssemblyOrder);
        }
        self.advance_with_prices(log, prices)?;
        if self.last_materialized_year < Some(year) {
            let mut rows = self.recurring.materialize_year(year, horizon_end);
            if self.nominal {
                rows.retain(|event| matches!(event, CashflowEvent::IncomeObserved { at, .. } if *at <= cutoff));
                rows.extend(
                    self.planned_income
                        .iter()
                        .filter_map(|(event, _)| match event {
                            CashflowEvent::IncomeObserved { at, .. }
                                if at.year() == year && *at <= horizon_end =>
                            {
                                Some(event.clone())
                            }
                            _ => None,
                        }),
                );
            }
            let prepared = rows
                .into_iter()
                .map(|event| self.prepare(event, None, prices))
                .collect::<Result<Vec<_>, _>>()?;
            for observation in prepared {
                self.observe_prepared(observation);
            }
            self.last_materialized_year = Some(year);
            self.last_materialized_cutoff = Some(cutoff);
        }
        Ok(self.extract_year(year))
    }

    pub(crate) fn extract_year(
        &self,
        year: i32,
    ) -> (AnnualReturn<USD>, BTreeMap<MemberId, AnnualReturn<CAD>>) {
        // 3. Extract. US is the joint return for the year. The CA member set =
        //    members with a NON-EMPTY year-Y return (⟺ they had year-Y income,
        //    since observe always creates a non-empty entry for year-Y income)
        //    UNION the bank members. `ca_per_member` accumulates every member
        //    ever seen on the path, so the filter at extraction is what keeps
        //    the result byte-identical to the year-scoped fold.
        let ty = TaxYear(year);
        let us_ret = self.us_proj.return_for_year(ty);
        let ca_returns: BTreeMap<MemberId, AnnualReturn<CAD>> = self
            .ca_per_member
            .iter()
            .filter_map(|(m, p)| {
                let ret = p.return_for_year(ty);
                if !ret.line_items.is_empty()
                    || !ret.opening_tax_paid.amount().is_zero()
                    || self.bank_members.contains(m)
                {
                    Some((*m, ret))
                } else {
                    None
                }
            })
            .collect();
        (us_ret, ca_returns)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use cashflow::SocialInsuranceFacet;
    use cashflow::event::CashflowEvent;
    use cashflow::facet::{CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet};
    use domain::currency::{Currency, USD};
    use domain::id::{EventId, MemberId, RecurringId};
    use domain::time::{Date, Timestamp};
    use events::{Actor, EventLog, SystemActor};
    use rust_decimal::Decimal;

    #[test]
    fn replacing_planned_income_reverses_its_original_fx_entry() {
        let member = MemberId::new();
        let mut actual = EventLog::in_memory();
        let amount = Currency::<USD>::from_f64(10_000.);
        let event = CashflowEvent::IncomePlanned {
            id: "future-pay".into(),
            category: "income".into(),
            member,
            amount,
            planned_for: Date::from_ymd(2027, 1, 1).unwrap(),
            facets: ltcg_facets(),
        };
        append(&mut actual, &event, 2026, 1);
        let mut cache = SettlementProjectionCache::new(BTreeSet::from([member]));
        cache.set_fx_rate(ExchangeRate::new(
            Decimal::new(5, 1),
            Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap()),
        ));
        cache.advance(&actual);
        cache.set_fx_rate(ExchangeRate::new(
            Decimal::new(8, 1),
            Timestamp::from_date(Date::from_ymd(2026, 6, 1).unwrap()),
        ));
        let mut empty = cache.clone();
        empty.replace_forecast_streams(
            &actual,
            &EventLog::in_memory(),
            Date::from_ymd(2026, 6, 1).unwrap(),
        );
        let (us, ca) = empty.settle_year(&actual, 2027, horizon(2027));
        assert!(us.line_items.values().all(|x| x.amount().is_zero()));
        assert!(
            ca[&member]
                .line_items
                .values()
                .all(|x| x.amount().is_zero()),
            "reversing at today's FX leaves phantom Canadian income"
        );
        // The live cache still has the original planned income and entry FX.
        let (_, live) = cache.settle_year(&actual, 2027, horizon(2027));
        assert_ne!(live[&member], ca[&member]);
    }

    #[test]
    fn opening_ledger_cache_matches_full_fold_including_payment_only_member() {
        let member = MemberId::new();
        let payment_only = MemberId::new();
        let mut log = EventLog::in_memory();
        append(
            &mut log,
            &CashflowEvent::TaxYearOpening {
                as_of: Date::from_ymd(2026, 9, 4).unwrap(),
                income: vec![cashflow::event::OpeningTaxIncome {
                    member,
                    usd: Currency::new(Decimal::from(60000)),
                    cad: Currency::new(Decimal::from(80000)),
                    facets: income_facets(),
                }],
                tax_paid_usd: Currency::new(Decimal::from(1000)),
                tax_paid_cad: BTreeMap::from([
                    (member, Currency::new(Decimal::from(20000))),
                    (payment_only, Currency::new(Decimal::from(3000))),
                ]),
                provenance: "synthetic ledger".into(),
            },
            2026,
            9,
        );
        let end = Date::from_ymd(2026, 12, 31).unwrap();
        let mut cache = SettlementProjectionCache::new(BTreeSet::new());
        for _ in 0..2 {
            let (us, ca) = cache.settle_year(&log, 2026, end);
            let (ref_us, ref_ca) = crate::returns::per_member_returns_for_year(&log, 2026, end, []);
            assert_eq!(
                us.line_items,
                ref_us.return_for_year(TaxYear(2026)).line_items
            );
            assert_eq!(us.opening_earned_income.amount(), Decimal::from(60000));
            assert_eq!(us.opening_tax_paid.amount(), Decimal::from(1000));
            assert_eq!(ca.len(), 2);
            let batched = crate::returns::per_member_returns_by_year_at_fx(
                &log,
                &[2026],
                end,
                &BTreeSet::new(),
                &BTreeMap::new(),
            );
            assert_eq!(batched[&2026].1.len(), 2);
            assert_eq!(
                batched[&2026]
                    .0
                    .return_for_year(TaxYear(2026))
                    .opening_tax_paid,
                us.opening_tax_paid
            );
            assert_eq!(
                batched[&2026].1[&payment_only]
                    .return_for_year(TaxYear(2026))
                    .opening_tax_paid,
                ca[&payment_only].opening_tax_paid
            );

            for (member, ret) in &ca {
                let expected = ref_ca[member].return_for_year(TaxYear(2026));
                assert_eq!(ret.line_items, expected.line_items);
                assert_eq!(ret.opening_earned_income, expected.opening_earned_income);
                assert_eq!(ret.opening_tax_paid, expected.opening_tax_paid);
            }
        }
    }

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

    fn append(log: &mut EventLog, ev: &CashflowEvent, year: i32, month: u32) {
        let at = Timestamp::from_date(Date::from_ymd(year, month, 1).unwrap());
        let env = cashflow::codec::encode(ev, EventId::new(), at, at, actor());
        log.append(env).unwrap();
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

    fn horizon(year: i32) -> Date {
        Date::from_ymd(year, 12, 31).unwrap()
    }

    fn deceased(log: &mut EventLog, member: MemberId, year: i32) {
        use domain::id::HouseholdId;
        let at = Timestamp::from_date(Date::from_ymd(year, 6, 1).unwrap());
        let ev = plan::HouseholdEvent::MemberDeceased {
            household: HouseholdId::new(),
            member,
            wealth_at_death: Currency::<USD>::new(Decimal::ZERO),
        };
        let env = plan::codec::household::encode(&ev, EventId::new(), at, at, actor());
        log.append(env).unwrap();
    }

    /// `latest_death` after advancing to `log.len()` equals
    /// `crate::last_death` for the same log: zero deaths (None), one death, and
    /// a multi-death log where a non-last (spousal-rollover) death precedes the
    /// later terminal death (must return the LAST).
    #[test]
    fn latest_death_matches_last_death() {
        // Zero deaths → None.
        let mut log = EventLog::in_memory();
        append(
            &mut log,
            &income_observed(MemberId::from_path_local(0, 0), 100_000, 2030, "cg"),
            2030,
            12,
        );
        let mut cache = SettlementProjectionCache::new(BTreeSet::new());
        cache.advance(&log);
        assert_eq!(cache.latest_death(), None);
        assert_eq!(cache.latest_death(), crate::last_death(&log));

        // One death.
        let mut log = EventLog::in_memory();
        let m = MemberId::from_path_local(0, 1);
        deceased(&mut log, m, 2040);
        let mut cache = SettlementProjectionCache::new(BTreeSet::new());
        cache.advance(&log);
        assert_eq!(cache.latest_death(), crate::last_death(&log));
        assert!(cache.latest_death().is_some_and(|(_, dm)| dm == m));

        // Multi-death: non-last (rollover) then later last → returns the LAST.
        let mut log = EventLog::in_memory();
        let first = MemberId::from_path_local(0, 1);
        let last = MemberId::from_path_local(0, 2);
        deceased(&mut log, first, 2040);
        deceased(&mut log, last, 2050);
        let mut cache = SettlementProjectionCache::new(BTreeSet::new());
        cache.advance(&log);
        assert_eq!(cache.latest_death(), crate::last_death(&log));
        assert!(cache.latest_death().is_some_and(|(_, dm)| dm == last));

        // Same via settle_year (which advances internally).
        let mut cache = SettlementProjectionCache::new(BTreeSet::new());
        let _ = cache.settle_year(&log, 2050, horizon(2050));
        assert_eq!(cache.latest_death(), crate::last_death(&log));
    }

    /// A member first seen via a realized `IncomeObserved` is lazily created
    /// and gets a correct (non-empty) CA return.
    #[test]
    fn lazy_member_creation_from_realized_income() {
        let m = MemberId::from_path_local(0, 0);
        let mut log = EventLog::in_memory();
        append(&mut log, &income_observed(m, 200_000, 2030, "cg"), 2030, 12);

        let mut cache = SettlementProjectionCache::new(BTreeSet::new());
        let (_us, ca) = cache.settle_year(&log, 2030, horizon(2030));

        assert!(
            ca.contains_key(&m),
            "member lazily created from realized income"
        );
        assert!(
            !ca[&m].line_items.is_empty(),
            "member's CA return reflects its realized income"
        );
    }

    /// A member first seen via a MATERIALIZED recurring income stream is lazily
    /// created and gets a correct CA return.
    #[test]
    fn lazy_member_creation_from_materialized_stream() {
        let m = MemberId::from_path_local(0, 0);
        let mut log = EventLog::in_memory();
        log.append({
            let ev = CashflowEvent::RecurringIncomeStarted {
                id: RecurringId::new(),
                category: "salary".into(),
                member: m,
                amount_per_period: Currency::<USD>::new(Decimal::new(5_000, 0)),
                period: cashflow::event::Period::Monthly,
                start: Date::from_ymd(2030, 1, 1).unwrap(),
                end: Some(Date::from_ymd(2030, 12, 31).unwrap()),
                facets: income_facets(),
            };
            let at = Timestamp::from_date(Date::from_ymd(2030, 1, 1).unwrap());
            cashflow::codec::encode(&ev, EventId::new(), at, at, actor())
        })
        .unwrap();

        let mut cache = SettlementProjectionCache::new(BTreeSet::new());
        let (_us, ca) = cache.settle_year(&log, 2030, horizon(2030));

        assert!(
            ca.contains_key(&m),
            "member lazily created from materialized stream"
        );
        assert!(
            !ca[&m].line_items.is_empty(),
            "member's CA return reflects its materialized salary"
        );
    }

    /// A bank-only member (no income) is present in `ca_returns` with an empty
    /// return — the superset invariant.
    #[test]
    fn bank_only_member_present_with_empty_return() {
        let income_member = MemberId::from_path_local(0, 0);
        let bank_only = MemberId::from_path_local(0, 1);
        let mut log = EventLog::in_memory();
        append(
            &mut log,
            &income_observed(income_member, 100_000, 2030, "cg"),
            2030,
            12,
        );

        let mut cache = SettlementProjectionCache::new([bank_only].into_iter().collect());
        let (_us, ca) = cache.settle_year(&log, 2030, horizon(2030));

        assert!(ca.contains_key(&bank_only), "bank-only member is seeded");
        assert!(
            ca[&bank_only].line_items.is_empty(),
            "bank-only member's CA return is empty (no income)"
        );
        assert!(ca.contains_key(&income_member));
        assert!(!ca[&income_member].line_items.is_empty());
    }

    /// Member-set filter parity for a single year against
    /// `per_member_returns_for_year` + the rewriter's old extraction.
    /// Multi-member, multi-year, with a bank-only member.
    #[test]
    fn single_year_filter_parity_with_per_member_returns_for_year() {
        let m0 = MemberId::from_path_local(0, 0);
        let m1 = MemberId::from_path_local(0, 1);
        let bank_only = MemberId::from_path_local(0, 2);

        let mut log = EventLog::in_memory();
        append(&mut log, &income_observed(m0, 100_000, 2027, "a"), 2027, 12);
        append(&mut log, &income_observed(m1, 50_000, 2027, "b"), 2027, 12);
        append(&mut log, &income_observed(m0, 200_000, 2028, "c"), 2028, 12);
        append(&mut log, &income_observed(m1, 75_000, 2029, "d"), 2029, 12);

        let bank: BTreeSet<MemberId> = [bank_only].into_iter().collect();

        // One cache replayed across the consecutive settlement years.
        let mut cache = SettlementProjectionCache::new(bank.clone());

        for year in [2027, 2028, 2029] {
            let (cache_us, cache_ca) = cache.settle_year(&log, year, horizon(year));

            // Reference: the year-scoped fold + the OLD rewriter extraction.
            let (us_proj, ca_proj) =
                crate::per_member_returns_for_year(&log, year, horizon(year), bank.iter().copied());
            let ty = TaxYear(year);
            let ref_us = us_proj.return_for_year(ty);
            // OLD rewriter mapped EVERY projection's `return_for_year`; the
            // year-scoped fold's member set is already {year-Y income} ∪ bank,
            // so this is the exact set the cache must reproduce.
            let ref_ca: BTreeMap<MemberId, AnnualReturn<CAD>> = ca_proj
                .iter()
                .map(|(m, p)| (*m, p.return_for_year(ty)))
                .collect();

            assert_eq!(
                cache_us.line_items, ref_us.line_items,
                "US year {year} diverged"
            );

            // Same member key set.
            let cache_keys: BTreeSet<MemberId> = cache_ca.keys().copied().collect();
            let ref_keys: BTreeSet<MemberId> = ref_ca.keys().copied().collect();
            assert_eq!(cache_keys, ref_keys, "CA member set year {year} diverged");

            for (m, ref_ret) in &ref_ca {
                assert_eq!(
                    cache_ca[m].line_items, ref_ret.line_items,
                    "CA member {m:?} year {year} diverged"
                );
            }
        }
    }
}
