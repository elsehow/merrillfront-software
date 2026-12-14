//! `ForcedMoveSampler` — the rent-control + forced-move lease-state overlay on
//! the inc2a market-rent process (ADR 0074 Decision 2 + Revision pt 4; inc2b,
//! tk 6rjdxt).
//!
//! ## The rent-risk channel
//!
//! A renter is **short housing services for life** (ADR 0074 Context §2). The
//! in-place lease is partially hedged — BC rent control caps the sitting tenant's
//! increase at (roughly) CPI — but a **forced move** (own-use eviction,
//! non-renewal, renoviction) re-strikes the rent to the *current market level*,
//! which has drifted up while the tenant sat. That market-reset jump is exactly
//! where the short bites, and owning's hedge value (Sinai & Souleles 2005) lives
//! in the resulting essential-shortfall tail. Modelling the **hazard** — not a
//! smooth rent drift — is what keeps that hedge value from self-erasing (the rent
//! level must stay anchored independently of the realized house-price path; ADR
//! 0074 Revision pt 4).
//!
//! ## The lease-state machine
//!
//! Per housing phase (a `housing_*` essential expense stream emitted by the
//! plan-loader, ADR 0074 Decision 2), the paid rent is a **step function**:
//!
//! - *sitting* — the paid rent is whatever it was last struck at; it does NOT
//!   compound here. (Flat-real CPI indexing while sitting is the global inflation
//!   layer — currently deferred engine-wide, so "flat-real" and "flat-nominal"
//!   coincide; when `InflationObserved` scaling lands it scales every stream
//!   uniformly, sitting rent included. This overlay therefore adds *only* the
//!   jump, which is why move-prob 0 reproduces inc1's flat stream byte-for-byte.)
//! - *forced move* — the paid rent is **re-struck to the market level**: the
//!   phase's t=0 anchor grown by the cumulative `SYNTH_HOUSE_CAPGAIN` realized
//!   since the phase started. What compounds is the **market level** (the size of
//!   the next jump), never the paid rent — so two successive moves both re-strike
//!   off the *anchor × market index*, not off each other.
//!
//! The re-strike rides the same `SYNTH_HOUSE_CAPGAIN` block-bootstrap leg the
//! equity/bond legs draw (one shared `hist_idx`), so the rent reset is
//! contemporaneous with — and historically correlated to — the portfolio shock.
//! Capgain is local-real; multiplying a (currently nominal) rent by cumulative
//! real capgain is consistent with the rest of the real-terms engine (inflation
//! deferred globally).
//!
//! ## Pattern
//!
//! Pre-drawn per-path hazard (the [`crate::disability`] template, not
//! unemployment's market-conditioned per-turn entry): forced moves are landlord-
//! driven and exogenous to the market, so the per-month Bernoulli is pre-drawn at
//! `init_path` from a single domain-mixed RNG (one draw-kind ⇒ the raw-seed
//! pattern, like [`crate::mortality`]). The **annual move probability is
//! bracketed, not tuned** (verdict-robustness, ADR 0074 Dec 7); the default of
//! `0.0` draws no moves ⇒ the rent streams are byte-identical to inc1.

use crate::sampler::Sampler;
use crate::sampler_util::{decimal_from_f64, emit, first_of_month};
use crate::view::SimView;
use cashflow::CurrencyFacet;
use cashflow::RecurringChange;
use cashflow::event::CashflowEvent;
use domain::currency::{Currency, USD};
use domain::id::RecurringId;
use domain::symbol::Symbol;
use domain::time::{Date, Timestamp};
use events::{EventEnvelope, SamplerId};
use rand::SeedableRng;
use rand_chacha::ChaCha8Rng;
use std::collections::BTreeSet;

/// The conventional category prefix the plan-loader stamps on a housing-need
/// rent stream (`housing_<phase>`, ADR 0074 Decision 2). The forced-move overlay
/// discovers exactly these streams.
const HOUSING_CATEGORY_PREFIX: &str = "housing_";

/// A housing-need rent stream discovered from the prior log at `init_path` — the
/// stream the forced-move overlay re-strikes. The `started_amount` is the phase's
/// **t=0 market anchor** (the home-cost-derived rent); the market level at any
/// later month is `started_amount × cumulative SYNTH_HOUSE_CAPGAIN` since `start`.
#[derive(Debug, Clone)]
pub struct HousingRentStream {
    pub id: RecurringId,
    /// The phase's t=0 market-rent anchor (the `RecurringExpenseStarted` amount).
    pub started_amount: Currency<USD>,
    pub start: Date,
    pub end: Option<Date>,
    /// The stream's denomination — recorded so
    /// the re-strike preserves it. The `AmountSet` magnitude is native; the facet
    /// stays on the stream (the projection's segment split preserves facets).
    pub currency: CurrencyFacet,
    /// The full `housing_<phase>` category (kept for legibility / debugging).
    pub category: String,
}

/// Walk a prior log and collect every housing-need rent stream — each
/// `RecurringExpenseStarted` whose category begins `housing_` (ADR 0074 Decision
/// 2). Returned in log order, which is phase order (the loader appends phases
/// sequentially), so the pre-draw RNG advances deterministically across phases.
pub fn housing_rent_streams(view: &SimView) -> Vec<HousingRentStream> {
    housing_rent_streams_from_log(view.log())
}

/// Discover housing rent streams directly from the plan log.
pub fn housing_rent_streams_from_log(log: &events::EventLog) -> Vec<HousingRentStream> {
    let mut out = Vec::new();
    for env in log.iter() {
        if env.variant != "CashflowEvent::RecurringExpenseStarted" {
            continue;
        }
        let Ok(CashflowEvent::RecurringExpenseStarted {
            id,
            category,
            amount_per_period,
            start,
            end,
            facets,
            ..
        }) = cashflow::codec::decode(env)
        else {
            continue;
        };
        if !category.starts_with(HOUSING_CATEGORY_PREFIX) {
            continue;
        }
        out.push(HousingRentStream {
            id,
            started_amount: amount_per_period,
            start,
            end,
            currency: facets.currency,
            category: category.to_string(),
        });
    }
    out
}

/// The CURRENT paid level of the `housing_<phase>` rent stream named `category`,
/// as of month `at` (ADR 0074 inc6) — the anchor (`RecurringExpenseStarted`)
/// overridden by the latest forced-move re-strike (`RecurringExpenseModified`
/// `AmountSet`, the ONLY modifier of housing streams) with event date `≤ at`.
/// `None` if no such stream exists. The owner's imputed-rent dividend reads this
/// to mirror the re-struck debit and stay net-hedged against forced moves; it is
/// the [`StrategyView::housing_rent_level`](crate::StrategyView::housing_rent_level)
/// backing read (a declared feature, not a raw-log walk in the strategy).
pub fn housing_rent_level_from_log(
    log: &events::EventLog,
    category: &str,
    at: Date,
) -> Option<Currency<USD>> {
    let mut id: Option<RecurringId> = None;
    let mut level: Option<Currency<USD>> = None;
    let mut latest_set: Option<Date> = None;
    for env in log.iter() {
        match env.variant.as_str() {
            "CashflowEvent::RecurringExpenseStarted" => {
                if let Ok(CashflowEvent::RecurringExpenseStarted {
                    id: sid,
                    category: cat,
                    amount_per_period,
                    ..
                }) = cashflow::codec::decode(env)
                {
                    if cat.as_str() == category {
                        id = Some(sid);
                        level = Some(amount_per_period);
                        latest_set = None;
                    }
                }
            }
            "CashflowEvent::RecurringExpenseModified" => {
                if let Ok(CashflowEvent::RecurringExpenseModified {
                    id: mid,
                    change: RecurringChange::AmountSet(amount),
                    at: when,
                }) = cashflow::codec::decode(env)
                {
                    if Some(mid) == id && when <= at && latest_set.is_none_or(|d| when >= d) {
                        level = Some(amount);
                        latest_set = Some(when);
                    }
                }
            }
            _ => {}
        }
    }
    level
}

/// The `RecurringId`s of every cashflow stream whose category starts with
/// `prefix` (latest start per category). Lets the housing overlay target the
/// PLAN-LOADER-synthesized rent-premium streams (`<phase>_flex_rent_r<i>`, one
/// per rent rung of the ladder — ADR 0117) for a `ModifyCashflowStream`
/// suppression when the household buys that phase's home (ADR 0074 Stage B
/// rent/own suppression — owning ⇒ renting none of the rungs).
pub fn housing_stream_ids_from_log(
    log: &events::EventLog,
    prefix: &str,
) -> Vec<domain::id::RecurringId> {
    let mut by_category: std::collections::BTreeMap<String, domain::id::RecurringId> =
        std::collections::BTreeMap::new();
    for env in log.iter() {
        if env.variant.as_str() == "CashflowEvent::RecurringExpenseStarted" {
            if let Ok(CashflowEvent::RecurringExpenseStarted {
                id: sid,
                category: cat,
                ..
            }) = cashflow::codec::decode(env)
            {
                if cat.as_str().starts_with(prefix) {
                    by_category.insert(cat.as_str().to_owned(), sid);
                }
            }
        }
    }
    by_category.into_values().collect()
}

/// Forced-move hazard parameters (ADR 0074 Revision pt 4). The annual move
/// probability is **bracketed in studies, not tuned** (ADR 0074 Dec 7); the
/// default `0.0` is the byte-identical-to-inc1 identity.
#[derive(Debug, Clone, Copy)]
pub struct ForcedMoveParams {
    /// Probability of a forced move in any given year while a lease is sitting.
    pub annual_move_prob: f64,
}

impl Default for ForcedMoveParams {
    fn default() -> Self {
        Self {
            annual_move_prob: 0.0,
        }
    }
}

/// Annual → monthly hazard, geometric (a year survives a move iff all 12 months
/// do). `≤ 0` ⇒ `0` (no moves); clamped at `1`.
fn monthly_move_hazard(annual: f64) -> f64 {
    if annual <= 0.0 {
        return 0.0;
    }
    1.0 - (1.0 - annual.min(1.0)).powf(1.0 / 12.0)
}

/// The rent-control + forced-move overlay sampler (ADR 0074 inc2b).
pub struct ForcedMoveSampler {
    params: ForcedMoveParams,
    sampler_id: SamplerId,
    /// The market leg the running rent level folds (default `SYNTH_HOUSE_CAPGAIN`,
    /// the inc2a housing-price flow).
    capgain_symbol: Symbol,
    /// Test seam (mirrors unemployment's `separation_pin`): when set, these
    /// horizon-month offsets are the move months for every active stream (within
    /// its window), bypassing the RNG — so a math test can assert exact re-strike
    /// amounts without reverse-engineering the Bernoulli draws.
    move_months_pin: Option<Vec<u32>>,
}

impl ForcedMoveSampler {
    /// Build the sampler. `id_prefix` namespaces the `SamplerId` (the canonical
    /// chain passes the run's prefix, mirroring the other hazard samplers).
    pub fn new(params: ForcedMoveParams, id_prefix: &str) -> Self {
        Self {
            params,
            sampler_id: SamplerId(format!("{id_prefix}-forced-move").into()),
            capgain_symbol: Symbol::new("SYNTH_HOUSE_CAPGAIN"),
            move_months_pin: None,
        }
    }

    /// Test seam: pin the forced-move month offsets (applied to every stream
    /// within its active window), bypassing the hazard draw.
    pub fn with_move_months_pin(mut self, months: Vec<u32>) -> Self {
        self.move_months_pin = Some(months);
        self
    }

    /// Override the market leg the running rent level folds (testing / decks that
    /// rename the housing column).
    pub fn with_capgain_symbol(mut self, symbol: Symbol) -> Self {
        self.capgain_symbol = symbol;
        self
    }
}

/// A discovered rent stream plus its pre-drawn move schedule and running market
/// level, carried per path.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
struct TrackedRent {
    id: RecurringId,
    /// Phase t=0 anchor — the re-strike is `started_amount × market_factor`.
    started_amount: Currency<USD>,
    start_offset: u32,
    /// Inclusive last active month offset (the stream's `end`, capped at the
    /// horizon). `None` ⇒ open-ended to the horizon end.
    end_offset: Option<u32>,
    /// Horizon-month offsets at which a forced move re-strikes this stream.
    move_months: BTreeSet<u32>,
    /// Cumulative `SYNTH_HOUSE_CAPGAIN` since the phase started (1.0 at start) —
    /// the market level as a multiple of the anchor.
    market_factor: f64,
}

/// Per-path state: the tracked housing rent streams with their pre-drawn moves.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct ForcedMovePathState {
    streams: Vec<TrackedRent>,
}

impl ForcedMovePathState {
    pub(crate) fn validate_checkpoint(&self) -> Result<(), &'static str> {
        let mut ids = BTreeSet::new();
        for stream in &self.streams {
            if !ids.insert(stream.id)
                || !stream.market_factor.is_finite()
                || stream.market_factor < 0.
                || stream
                    .end_offset
                    .is_some_and(|end| end < stream.start_offset)
                || stream.move_months.iter().any(|m| {
                    *m < stream.start_offset || stream.end_offset.is_some_and(|end| *m > end)
                })
            {
                return Err("invalid archived forced-move state");
            }
        }
        Ok(())
    }
    /// Number of housing rent streams tracked this path (0 ⇒ the overlay is inert
    /// — e.g. a plan with no `housing_*` streams). Mirrors
    /// [`crate::unemployment::UnemploymentPathState::tracked_member_count`].
    pub fn tracked_stream_count(&self) -> usize {
        self.streams.len()
    }

    /// The pre-drawn move-month offsets for stream `id` (test introspection).
    pub fn move_months_for(&self, id: RecurringId) -> Option<Vec<u32>> {
        self.streams
            .iter()
            .find(|s| s.id == id)
            .map(|s| s.move_months.iter().copied().collect())
    }
}

impl Sampler for ForcedMoveSampler {
    type PathState = ForcedMovePathState;

    fn init_path(&self, view: &SimView, seed: u64) -> Self::PathState {
        use rand::Rng;
        let horizon = view.horizon();
        let anchor = horizon.start_at;
        let len = horizon.len_months();
        let last_offset = len.saturating_sub(1);
        let monthly = monthly_move_hazard(self.params.annual_move_prob);

        // ONE RNG, seeded once from the (already domain-mixed) path seed and
        // advanced naturally across the log-ordered streams — the single-draw-kind
        // raw-seed pattern (mortality precedent; see `crate::rng_mix`). A separate
        // domain-mixed stream, so whether or not it advances cannot perturb any
        // other sampler's draws.
        let mut rng = ChaCha8Rng::seed_from_u64(seed);

        let mut streams = Vec::new();
        for s in housing_rent_streams(view) {
            let start_offset = Timestamp::from_date(s.start).months_since(anchor);
            let end_offset = s.end.map(|e| {
                Timestamp::from_date(e)
                    .months_since(anchor)
                    .min(last_offset)
            });
            let window_end = end_offset.unwrap_or(last_offset);

            let mut move_months = BTreeSet::new();
            if let Some(pin) = &self.move_months_pin {
                for &m in pin {
                    if m >= start_offset && m <= window_end {
                        move_months.insert(m);
                    }
                }
            } else if monthly > 0.0 && start_offset <= window_end {
                // Month-by-month Bernoulli over the phase's active window (the
                // disability onset pre-draw, scoped to the lease window).
                for m in start_offset..=window_end {
                    let u: f64 = rng.r#gen();
                    if u < monthly {
                        move_months.insert(m);
                    }
                }
            }

            streams.push(TrackedRent {
                id: s.id,
                started_amount: s.started_amount,
                start_offset,
                end_offset,
                move_months,
                market_factor: 1.0,
            });
        }
        ForcedMovePathState { streams }
    }

    fn sample(
        &self,
        view: &SimView,
        state: &mut Self::PathState,
        t: Timestamp,
        seed: u64,
        event_id_counter: &mut u64,
    ) -> Vec<EventEnvelope> {
        let mut out = Vec::new();
        let m_target = t.months_since(view.horizon().start_at);
        let next_month = {
            let ym = cashflow::schedule::YearMonth::from_date(first_of_month(t)).next();
            Date::from_ymd(ym.year(), ym.month(), 1).expect("a valid first-of-month")
        };

        // The realized housing capgain through the PREVIOUS turn (the runner folds
        // this turn's market emission only after the whole chain fires — ADR
        // 0053). `None` (no observation yet, or a deck without the housing leg)
        // folds as 0.0 ⇒ the rent level simply doesn't drift.
        let capgain = view
            .market()
            .latest_return_f64(&self.capgain_symbol)
            .unwrap_or(0.0);

        for st in state.streams.iter_mut() {
            if m_target < st.start_offset {
                continue; // phase not started yet
            }
            if let Some(end) = st.end_offset {
                if m_target > end {
                    continue; // phase ended
                }
            }
            // Grow the running market level by the prior month's capgain (the
            // phase's first month carries no prior growth, factor stays 1.0).
            if m_target > st.start_offset {
                st.market_factor *= 1.0 + capgain;
            }
            // A forced move re-strikes the paid rent to the current market level
            // (= anchor × cumulative capgain). What compounds is THIS level, never
            // the previously-struck paid rent.
            // The new rent is due from the next month: a month's events come
            // after its spending, decided and paid at the old rent.
            if st.move_months.contains(&m_target) {
                let new_amount = Currency::<USD>::new(
                    st.started_amount.amount() * decimal_from_f64(st.market_factor),
                );
                let ev = CashflowEvent::RecurringExpenseModified {
                    id: st.id,
                    change: RecurringChange::AmountSet(new_amount),
                    at: next_month,
                };
                out.push(emit(&self.sampler_id, &ev, t, seed, event_id_counter));
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::household_state::HouseholdSnapshot;
    use crate::portfolio_state::PortfolioState;
    use crate::tax_state::TaxState;
    use cashflow::CashflowState;
    use cashflow::event::Period;
    use cashflow::facet::{FacetBag, PathDependenceFacet, SocialInsuranceFacet, TaxFacet};
    use cashflow::{CategoryFacet, Condition};
    use domain::id::{EventId, HouseholdId, MemberId};
    use domain::rate::ReturnRate;
    use domain::sex::Sex;
    use domain::time::{Date, TimeRange, Timestamp};
    use events::{Actor, EventLog, SystemActor};
    use plan::{HouseholdEvent, PersonEvent, build_event, build_person_event};
    use preference::PreferenceSnapshot;
    use rust_decimal::Decimal;
    use rust_decimal::prelude::ToPrimitive;
    use test_support::ts;

    /// First-of-month `Timestamp` for horizon offset `m` from 2026-01.
    fn off(m: u32) -> Timestamp {
        ts(2026 + (m / 12) as i32, 1 + m % 12)
    }

    fn actor() -> Actor {
        Actor::System(SystemActor::InitialPlanIngest)
    }

    /// A household log (Founded + one adult) plus the given housing rent phases,
    /// each `(phase_label, monthly_cad_anchor, start_year, end_year)`. Returns the
    /// log, the member, and the streams' `RecurringId`s in phase order.
    fn housing_log(phases: &[(&str, i64, i32, i32)]) -> (EventLog, MemberId, Vec<RecurringId>) {
        let mut log = EventLog::in_memory();
        let founding = ts(2026, 1);
        let hh = HouseholdId::new();
        let member = MemberId::new();
        log.append(build_event(
            &HouseholdEvent::Founded {
                id: hh,
                founding_member: member,
            },
            EventId::new(),
            founding,
            actor(),
        ))
        .unwrap();
        log.append(build_person_event(
            &PersonEvent::Birthed {
                id: member,
                dob: Date::from_ymd(1986, 1, 1).unwrap(),
                citizenship: vec![],
                sex: Sex::Male,
            },
            EventId::new(),
            founding,
            actor(),
        ))
        .unwrap();
        let mut ids = Vec::new();
        for (phase, anchor, start_year, end_year) in phases {
            let id = RecurringId::new();
            ids.push(id);
            let ev = CashflowEvent::RecurringExpenseStarted {
                id,
                category: format!("housing_{phase}").into(),
                payer: member,
                amount_per_period: Currency::<USD>::new(Decimal::new(*anchor, 0)),
                period: Period::Monthly,
                start: Date::from_ymd(*start_year, 1, 1).unwrap(),
                end: Some(Date::from_ymd(*end_year, 12, 31).unwrap()),
                facets: FacetBag {
                    category: CategoryFacet::Essential,
                    path_dependence: PathDependenceFacet::Independent,
                    tax: TaxFacet::TaxFree,
                    social_insurance: SocialInsuranceFacet::None,
                    currency: CurrencyFacet::Cad,
                },
                condition: Condition::AnyMemberAlive(vec![member]),
            };
            log.append(cashflow::codec::encode(
                &ev,
                EventId::new(),
                ts(*start_year, 1),
                ts(*start_year, 1),
                actor(),
            ))
            .unwrap();
        }
        (log, member, ids)
    }

    /// A `MarketState` whose latest `SYNTH_HOUSE_CAPGAIN` is the constant monthly
    /// capgain `c` — every turn's "prior realized return" reads as `c`.
    fn market_with_capgain(c: Decimal) -> EventLog {
        let mut mlog = EventLog::in_memory();
        let payload = market::events::MarketEvent::ReturnsObserved {
            symbol: Symbol::new("SYNTH_HOUSE_CAPGAIN"),
            return_: ReturnRate::new(c),
        };
        mlog.append(market::codec::encode(
            &payload,
            EventId::new(),
            ts(2026, 1),
            ts(2026, 1),
            actor(),
        ))
        .unwrap();
        mlog
    }

    #[test]
    fn housing_rent_level_reads_anchor_then_latest_restrike() {
        let (mut log, _m, ids) = housing_log(&[("family", 5_000, 2029, 2085)]);
        let cat = "housing_family";
        let mid_phase = Date::from_ymd(2035, 6, 1).unwrap();
        // Before any re-strike: the t=0 anchor.
        assert_eq!(
            housing_rent_level_from_log(&log, cat, mid_phase)
                .unwrap()
                .amount(),
            Decimal::new(5_000, 0)
        );
        // A forced move re-strikes the debit to 7_000 at 2040-01 (a later move to
        // 9_000 at 2050-01 supersedes it past that date).
        for (amt, year) in [(7_000i64, 2040), (9_000, 2050)] {
            let ev = CashflowEvent::RecurringExpenseModified {
                id: ids[0],
                change: RecurringChange::AmountSet(Currency::<USD>::new(Decimal::new(amt, 0))),
                at: Date::from_ymd(year, 1, 1).unwrap(),
            };
            log.append(cashflow::codec::encode(
                &ev,
                EventId::new(),
                ts(year, 1),
                ts(year, 1),
                actor(),
            ))
            .unwrap();
        }
        // Pre-first-move date still reads the anchor.
        assert_eq!(
            housing_rent_level_from_log(&log, cat, mid_phase)
                .unwrap()
                .amount(),
            Decimal::new(5_000, 0)
        );
        // Between the two moves: the first re-strike.
        let between = Date::from_ymd(2045, 1, 1).unwrap();
        assert_eq!(
            housing_rent_level_from_log(&log, cat, between)
                .unwrap()
                .amount(),
            Decimal::new(7_000, 0)
        );
        // After the second: the latest re-strike.
        let after = Date::from_ymd(2060, 1, 1).unwrap();
        assert_eq!(
            housing_rent_level_from_log(&log, cat, after)
                .unwrap()
                .amount(),
            Decimal::new(9_000, 0)
        );
        // An unknown category ⇒ None.
        assert!(housing_rent_level_from_log(&log, "housing_nope", after).is_none());
    }

    /// Drive `init_path` + `sample` over offsets `0..=max` against a fixed market,
    /// returning every re-strike as `(offset, id, struck_amount_f64)`.
    fn run(
        sampler: &ForcedMoveSampler,
        hh_log: &EventLog,
        market_log: &EventLog,
        horizon_len: u32,
        max: u32,
        seed: u64,
    ) -> Vec<(u32, RecurringId, f64)> {
        let household = HouseholdSnapshot::from_log(hh_log).unwrap();
        let portfolio = PortfolioState::new(1_000_000.0, 0.6);
        let market = market::MarketState::from_log(market_log);
        let cashflow = CashflowState::empty();
        let pref = PreferenceSnapshot::default();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), horizon_len);
        let view = SimView::new(
            hh_log, &portfolio, &market, &cashflow, &pref, &household, &tax, &horizon,
        );
        let mut state = sampler.init_path(&view, seed);
        let mut counter = 0u64;
        let mut strikes = Vec::new();
        for m in 0..=max {
            let evs = sampler.sample(&view, &mut state, off(m), seed, &mut counter);
            for env in evs {
                if let Ok(CashflowEvent::RecurringExpenseModified {
                    id,
                    change: RecurringChange::AmountSet(a),
                    ..
                }) = cashflow::codec::decode(&env)
                {
                    strikes.push((m, id, a.amount().to_f64().unwrap()));
                }
            }
        }
        strikes
    }

    #[test]
    fn discovers_housing_streams_by_category_prefix() {
        let (mut log, member, ids) = housing_log(&[("family", 4000, 2026, 2050)]);
        // A non-housing essential expense must NOT be discovered.
        let groceries = CashflowEvent::RecurringExpenseStarted {
            id: RecurringId::new(),
            category: "groceries".into(),
            payer: member,
            amount_per_period: Currency::<USD>::new(Decimal::new(900, 0)),
            period: Period::Monthly,
            start: Date::from_ymd(2026, 1, 1).unwrap(),
            end: None,
            facets: FacetBag {
                category: CategoryFacet::Essential,
                path_dependence: PathDependenceFacet::Independent,
                tax: TaxFacet::TaxFree,
                social_insurance: SocialInsuranceFacet::None,
                currency: CurrencyFacet::Usd,
            },
            condition: Condition::MemberAlive(member),
        };
        log.append(cashflow::codec::encode(
            &groceries,
            EventId::new(),
            ts(2026, 1),
            ts(2026, 1),
            actor(),
        ))
        .unwrap();

        let streams = housing_rent_streams_from_log(&log);
        assert_eq!(streams.len(), 1, "only the housing_* stream is discovered");
        assert_eq!(streams[0].id, ids[0]);
        assert_eq!(streams[0].started_amount.amount(), Decimal::new(4000, 0));
        assert_eq!(streams[0].currency, CurrencyFacet::Cad);
        assert_eq!(streams[0].category, "housing_family");
    }

    #[test]
    fn zero_move_prob_is_the_byte_identical_default() {
        // ADR 0074: default annual_move_prob 0 ⇒ no moves pre-drawn ⇒ the rent
        // stream is byte-identical to inc1 (no RecurringExpenseModified at all).
        let (log, _, ids) = housing_log(&[("family", 4000, 2026, 2050)]);
        let market = market_with_capgain(Decimal::new(100, 4)); // 1%/mo — irrelevant
        let sampler = ForcedMoveSampler::new(ForcedMoveParams::default(), "test");
        let strikes = run(&sampler, &log, &market, 360, 120, 42);
        assert!(strikes.is_empty(), "no moves at the zero-prob default");

        // And the path state tracks the stream but predraws an empty schedule.
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let portfolio = PortfolioState::new(1_000_000.0, 0.6);
        let market_state = market::MarketState::from_log(&market);
        let cashflow = CashflowState::empty();
        let pref = PreferenceSnapshot::default();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 360);
        let view = SimView::new(
            &log,
            &portfolio,
            &market_state,
            &cashflow,
            &pref,
            &household,
            &tax,
            &horizon,
        );
        let state = sampler.init_path(&view, 42);
        assert_eq!(state.tracked_stream_count(), 1);
        assert_eq!(state.move_months_for(ids[0]).unwrap(), Vec::<u32>::new());
    }

    #[test]
    fn pinned_move_restrikes_to_cumulative_market_level() {
        // One phase from t=0, anchor $4000, constant 1%/mo capgain, a forced move
        // pinned at month 12: the re-strike is anchor × (1.01)^12.
        let (log, _, ids) = housing_log(&[("family", 4000, 2026, 2050)]);
        let market = market_with_capgain(Decimal::new(100, 4)); // 0.01
        let sampler = ForcedMoveSampler::new(ForcedMoveParams::default(), "test")
            .with_move_months_pin(vec![12]);
        let strikes = run(&sampler, &log, &market, 360, 24, 1);
        assert_eq!(strikes.len(), 1, "exactly one move");
        let (m, id, amount) = strikes[0];
        assert_eq!(m, 12);
        assert_eq!(id, ids[0]);
        let expected = 4000.0 * 1.01_f64.powi(12);
        assert!(
            (amount - expected).abs() < 1.0,
            "struck {amount} vs market level {expected}"
        );
    }

    #[test]
    fn successive_moves_track_market_level_not_paid_rent() {
        // Two moves (months 12 and 24). What compounds is the MARKET level (from
        // the anchor), never the previously-struck paid rent — so strike #2 is
        // anchor × (1.01)^24, and paid rent is a step function (flat between
        // moves: exactly two events, none in between).
        let (log, _, _) = housing_log(&[("family", 4000, 2026, 2050)]);
        let market = market_with_capgain(Decimal::new(100, 4));
        let sampler = ForcedMoveSampler::new(ForcedMoveParams::default(), "test")
            .with_move_months_pin(vec![12, 24]);
        let strikes = run(&sampler, &log, &market, 360, 36, 1);
        assert_eq!(strikes.len(), 2, "step function: only the two move months");
        let expected1 = 4000.0 * 1.01_f64.powi(12);
        let expected2 = 4000.0 * 1.01_f64.powi(24);
        assert!((strikes[0].2 - expected1).abs() < 1.0);
        assert!((strikes[1].2 - expected2).abs() < 1.0);
    }

    #[test]
    fn move_outside_the_phase_window_does_not_fire() {
        // Phase ends 2026-12 (offset 11); a move pinned at offset 20 is past the
        // window and emits nothing.
        let (log, _, _) = housing_log(&[("current", 4000, 2026, 2026)]);
        let market = market_with_capgain(Decimal::new(100, 4));
        let sampler = ForcedMoveSampler::new(ForcedMoveParams::default(), "test")
            .with_move_months_pin(vec![20]);
        let strikes = run(&sampler, &log, &market, 360, 30, 1);
        assert!(strikes.is_empty(), "no re-strike past the phase end");
    }

    #[test]
    fn multiple_phases_restrike_independently_from_their_own_anchors() {
        // Phase A [2026, 2026] anchor 4000; phase B [2027, 2030] anchor 6000.
        // Moves pinned at offsets 6 (in A) and 18 (in B): each re-strikes off its
        // OWN anchor and OWN phase-start (B's factor counts from offset 12).
        let (log, _, ids) =
            housing_log(&[("current", 4000, 2026, 2026), ("family", 6000, 2027, 2030)]);
        let market = market_with_capgain(Decimal::new(100, 4));
        let sampler = ForcedMoveSampler::new(ForcedMoveParams::default(), "test")
            .with_move_months_pin(vec![6, 18]);
        let strikes = run(&sampler, &log, &market, 360, 30, 1);
        assert_eq!(strikes.len(), 2);
        // Phase A: struck at 6, factor (1.01)^6 off anchor 4000.
        let a = strikes
            .iter()
            .find(|s| s.1 == ids[0])
            .expect("phase A strike");
        assert_eq!(a.0, 6);
        assert!((a.2 - 4000.0 * 1.01_f64.powi(6)).abs() < 1.0);
        // Phase B: struck at 18, factor (1.01)^(18-12) off anchor 6000.
        let b = strikes
            .iter()
            .find(|s| s.1 == ids[1])
            .expect("phase B strike");
        assert_eq!(b.0, 18);
        assert!((b.2 - 6000.0 * 1.01_f64.powi(6)).abs() < 1.0);
    }

    #[test]
    fn positive_hazard_predraws_some_moves_over_a_long_window() {
        // A high annual hazard over a long window draws at least one move (the RNG
        // path is deterministic in the seed; this guards the Bernoulli wiring, not
        // a calibrated rate).
        let (log, _, ids) = housing_log(&[("family", 4000, 2026, 2085)]);
        let market = market_with_capgain(Decimal::new(100, 4));
        let sampler = ForcedMoveSampler::new(
            ForcedMoveParams {
                annual_move_prob: 0.3,
            },
            "test",
        );
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let portfolio = PortfolioState::new(1_000_000.0, 0.6);
        let market_state = market::MarketState::from_log(&market);
        let cashflow = CashflowState::empty();
        let pref = PreferenceSnapshot::default();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 720);
        let view = SimView::new(
            &log,
            &portfolio,
            &market_state,
            &cashflow,
            &pref,
            &household,
            &tax,
            &horizon,
        );
        let a = sampler.init_path(&view, 7);
        let b = sampler.init_path(&view, 7);
        assert!(
            !a.move_months_for(ids[0]).unwrap().is_empty(),
            "a 30%/yr hazard over 60yr should draw moves"
        );
        assert_eq!(
            a.move_months_for(ids[0]).unwrap(),
            b.move_months_for(ids[0]).unwrap(),
            "deterministic in the seed"
        );
    }
}
