//! Per-path scoring — `score_path(&SimView) -> PathScore`.
//!
//! Strategy-agnostic. Reads the EventLog via SimView projections.
//!
//! Post-ADR 0082 (the ES/CVaR objective vector is retired) it computes only the
//! scalars the cross-path aggregator (`PolicyScore`) needs:
//! - `essential_shortfall`: Σ_t max(0, plan_essential_t - realized_essential_t)
//!   in real $ — the essentials feasibility metric (ADR 0072).
//! - `lifespan_months`: month of last `MemberDeceased` that brings the
//!   household to 0 members; or the full horizon if at least one member survives.
//! - `terminal_wealth`: `wealth_at_death` of the last MemberDeceased when the
//!   household ends, or `portfolio.balance` at horizon when members survive —
//!   the LIVED-frame estate diagnostic.
//! - `prescribed_equity_pct`: the turn-0 prescribed stock fraction.
//!
//! Per docs/architecture/decisions/0009-scoring-layer.md and 0082.

use cashflow::schedule::YearMonth;
use cashflow::view::MfnWindow;
use sim::view::SimView;

/// Per-path summary of the scalars the cross-path aggregator (`PolicyScore`)
/// needs: the essentials feasibility shortfall plus three parameter-free
/// diagnostics.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct PathScore {
    /// Σ_t max(0, plan_essential_t - realized_essential_t), real $. Measured
    /// against the plan's per-month essential expense (ADR 0013). Per-path basis
    /// for `PolicyScore.ess_es` — the essentials feasibility metric (ADR 0072).
    pub essential_shortfall: f64,
    /// Realized end-of-life month (or horizon if the household survives).
    /// Per-path basis for `PolicyScore.{mean,median}_lifespan_months`.
    pub lifespan_months: u32,
    /// Wealth at end-of-life (or at horizon if survives), real $. Per-path basis
    /// for `PolicyScore.median_bequest`.
    pub terminal_wealth: f64,
    /// Turn-0 prescribed savings-portfolio stock fraction (deterministic across
    /// paths — computed from initial wealth/NPV before any returns). Read from
    /// the `Action::Allocation` log entry at month 0. Diagnostic only. 0.0 when
    /// no allocation is logged at turn 0 (e.g. strategies that do not emit
    /// `Action::Allocation`).
    pub prescribed_equity_pct: f64,
}

#[cfg(test)]
impl PathScore {
    /// Test-only all-zero baseline for struct-update literals
    /// (`PathScore { field_under_test: v, ..PathScore::zeroed() }`). Not a
    /// production `Default`: a zeroed score is not a meaningful score, only a
    /// test fixture base.
    pub(crate) fn zeroed() -> Self {
        PathScore {
            essential_shortfall: 0.0,
            lifespan_months: 0,
            terminal_wealth: 0.0,
            prescribed_equity_pct: 0.0,
        }
    }
}

/// Score a completed path.
///
/// Strategy-agnostic and preference-free: essential targets come from `view`'s
/// cashflow + household projections. Post-ADR 0082 it computes only the
/// essentials feasibility shortfall + the lifespan / bequest / equity
/// diagnostics; the retired ES/CVaR objective machinery (flex L2, lifestyle
/// surplus, ICU, beneficiary EU-FR, the Oct-2040 net-worth checkpoint) is gone.
pub fn score_path(view: &SimView<'_>) -> PathScore {
    score_path_observing_essentials(view, |_| {})
}

/// Exact monthly inputs to the native essentials score. Amounts are real USD
/// at each month's observed currency valuation; housing uses its funded native
/// demand, including scheduled cash costs, rather than the old rent forecast.
#[derive(Clone, Debug, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct EssentialPeriod {
    pub month: usize,
    pub need_usd: f64,
    pub shortfall_usd: f64,
}

/// Retain the monthly score evidence without defining a second essentials
/// calculation. The ordinary scalar-only scorer does not allocate this vector.
pub(crate) fn score_path_with_essentials(view: &SimView<'_>) -> (PathScore, Vec<EssentialPeriod>) {
    let mut periods = Vec::new();
    let score = score_path_observing_essentials(view, |p| periods.push(p));
    (score, periods)
}

fn score_path_observing_essentials(
    view: &SimView<'_>,
    mut observe: impl FnMut(EssentialPeriod),
) -> PathScore {
    let (lifespan_months, terminal_wealth) = compute_lifespan_and_terminal_wealth(view);
    let horizon_months = view.horizon().len_months();
    let cap = lifespan_months.min(horizon_months);

    // Essential shortfall is measured against the plan's per-month essential
    // expense (ADR 0013), valued at the FX rate realized in each month
    // (`cashflow_scored` folds the path log's per-month SYNTH_CADUSD levels; on a
    // constant-FX / USD path it is byte-identical to `cashflow()`). merrillfront-a9dj.
    let horizon = view.horizon();
    let start_date = horizon.start_at.date();
    let window_origin = YearMonth::new(start_date.year(), start_date.month()).unwrap();
    // Completed native paths have observed prices only for lived months.
    // Do not value scheduled post-death flows merely to discard them below.
    let window = MfnWindow::from_origin(window_origin, cap as usize);
    let scored = view.cashflow_scored();
    let essential_targets_by_month = scored.essential_per_month(window);
    let housing = crate::housing_path::observed(view, cap as usize);

    // v1.0.6 perf: pre-bucket withdrawals once instead of calling
    // `view.withdrawal_at_month(m)` per month (which walks the full log).
    // Replaces O(log · cap) with O(log + cap).
    let withdrawals_by_month = view.collect_withdrawals_by_month();

    let mut essential_shortfall = 0.0_f64;
    for m in 0..cap {
        let essential_f = withdrawals_by_month
            .get(m as usize)
            .and_then(|w| w.as_ref())
            .map(|w| w.essential.to_f64_lossy())
            .unwrap_or(0.0);
        let essential_target_t = housing
            .as_ref()
            .map(|h| h[m as usize].observation.essential_demand_usd)
            .unwrap_or_else(|| {
                essential_targets_by_month
                    .get(m as usize)
                    .copied()
                    .unwrap_or(0.0)
            });
        let shortfall_usd = (essential_target_t - essential_f).max(0.);
        essential_shortfall += shortfall_usd;
        observe(EssentialPeriod {
            month: m as usize,
            need_usd: essential_target_t,
            shortfall_usd,
        });
    }

    PathScore {
        essential_shortfall,
        lifespan_months: cap,
        terminal_wealth,
        prescribed_equity_pct: view.allocation_at_month(0).map(|f| f as f64).unwrap_or(0.0),
    }
}

/// Month index (0 = eval_date) of the net-worth checkpoint: October 2040. ADR 0061.
///
/// A fixed calendar checkpoint (≈ the household's mid-life / retirement point)
/// that can't be gamed by withdrawal timing. The runner config emits the
/// `BalanceObserved` snapshot at this month for the live per-month net-worth CSV
/// (`finplan score` per-path diagnostics); kept after ADR 0082 because the
/// runner-snapshot plumbing (`registry::snapshot_months`) still uses it. Clamped
/// at 0 if `eval_date` is already past Oct 2040.
pub fn nw_snapshot_month(eval_date: chrono::NaiveDate) -> u32 {
    use chrono::Datelike;
    let months = (2040 - eval_date.year()) * 12 + (10 - eval_date.month() as i32);
    months.max(0) as u32
}

/// Month-index half-open range `[start, end)` (0 = `eval_date`) of the fixed
/// 2036-01 .. 2046-12 "midlife" window (the active early-retirement "go-go"
/// years). Tags each month of a [`MonthlyProfile`] as in/out of window for the
/// profile diagnostics; a fixed CALENDAR window that can't be gamed by spending
/// timing and stays comparable across strategies. Mirrors `nw_snapshot_month`'s
/// eval-date arithmetic.
///
/// Clamped to non-negative indices: if `eval_date` is past 2036-01 the window
/// opens at month 0; if past 2046-12 the range is empty (`start >= end`). For
/// the canonical 2026-01 start it is `120..252` (132 months, Jan-2036..Dec-2046).
pub fn midlife_window_months(eval_date: chrono::NaiveDate) -> std::ops::Range<u32> {
    use chrono::Datelike;
    let y = eval_date.year();
    let m = eval_date.month() as i32;
    let start = ((2036 - y) * 12 + (1 - m)).max(0) as u32;
    // 2046-12 is the last in-window month; +1 makes the upper bound exclusive.
    let end = ((2046 - y) * 12 + (12 - m) + 1).max(0) as u32;
    start..end
}

/// Per-path monthly telemetry over the path's LIVED horizon (`0..cap`,
/// `cap = lifespan.min(horizon)`). Built by [`monthly_profile_from_view`] from
/// the SAME `SimView` accessors + window [`score_path`] uses. Feeds the cohort /
/// per-path profile diagnostics ([`crate::profile_output`]) — the surviving
/// human-facing diagnostic that keeps the month axis (the scored objective
/// collapses the lived horizon to scalars, hiding WHERE in time an intervention
/// moves surplus / shortfall). All vecs have length `cap`.
#[derive(Debug, Clone)]
pub struct MonthlyProfile {
    /// Lived months = `lifespan.min(horizon)`. Every vec below has this length.
    pub cap: u32,
    /// Half-open `[start, end)` midlife-window month range
    /// ([`midlife_window_months`]); lets the consumer tag each month in/out of
    /// window without re-deriving it. Same for every path on a given start date.
    pub window: std::ops::Range<u32>,
    /// Plan flex target per month, real USD (CAD-valued at the path rate).
    pub planned_flex: Vec<f64>,
    /// Realized **flexible-only** withdrawal per month (`Withdrawal.flexible`,
    /// excluding discretionary): `realized_flex[m] == flexible_f`, NOT
    /// flex-plus-disc (pinned by `realized_flex_excludes_discretionary`).
    pub realized_flex: Vec<f64>,
    /// Realized flexible + discretionary spend per month.
    pub realized_flex_plus_disc: Vec<f64>,
    /// Above-plan surplus `max(0, (flex + disc) − plan)` per month.
    pub surplus_pos: Vec<f64>,
    /// Below-plan shortfall `max(0, plan − flex)` per month.
    pub flex_shortfall_pos: Vec<f64>,
}

impl MonthlyProfile {
    /// The flexible budget over the lived months, and what was paid toward
    /// it: each month, what was paid or the month's budget, whichever is
    /// less. Real USD.
    pub fn flexible_planned_and_paid(&self) -> (f64, f64) {
        let planned = self.planned_flex.iter().sum::<f64>();
        let paid = self
            .planned_flex
            .iter()
            .zip(&self.flex_shortfall_pos)
            .map(|(plan, short)| plan - short)
            .sum::<f64>();
        (planned, paid)
    }
}

/// The path's lived month count `cap = lifespan.min(horizon)` — the loop bound
/// [`score_path`] uses. Exposed so per-path readers can pass the SAME `cap`
/// without re-deriving the lifespan logic.
pub fn lived_months(view: &SimView<'_>) -> u32 {
    let (lifespan_months, _) = compute_lifespan_and_terminal_wealth(view);
    lifespan_months.min(view.horizon().len_months())
}

/// Build a [`MonthlyProfile`] from a completed path's `SimView`, reusing the
/// exact per-month accessors + window of [`score_path`]. Pure (no I/O, no
/// clocks). Diagnostic seam for the per-month profile output
/// ([`crate::profile_output`]); not on the scoring hot path.
pub fn monthly_profile_from_view(view: &SimView<'_>) -> MonthlyProfile {
    let (lifespan_months, _terminal_wealth) = compute_lifespan_and_terminal_wealth(view);
    let horizon_months = view.horizon().len_months();
    let cap = lifespan_months.min(horizon_months);

    let horizon = view.horizon();
    let start_date = horizon.start_at.date();
    let window_origin = YearMonth::new(start_date.year(), start_date.month()).unwrap();
    let window = MfnWindow::from_origin(window_origin, cap as usize);
    let scored = view.cashflow_scored();
    let flex_targets_by_month = scored.flex_per_month(window);
    let housing = crate::housing_path::observed(view, cap as usize);
    let withdrawals_by_month = view.collect_withdrawals_by_month();

    let start_naive = chrono::NaiveDate::from_ymd_opt(start_date.year(), start_date.month(), 1)
        .expect("horizon start year/month always form a valid first-of-month date");
    let midlife = midlife_window_months(start_naive);

    let n = cap as usize;
    let mut planned_flex = Vec::with_capacity(n);
    let mut realized_flex = Vec::with_capacity(n);
    let mut realized_flex_plus_disc = Vec::with_capacity(n);
    let mut surplus_pos = Vec::with_capacity(n);
    let mut flex_shortfall_pos = Vec::with_capacity(n);

    for m in 0..cap {
        let (flexible_f, discretionary_f) = withdrawals_by_month
            .get(m as usize)
            .and_then(|w| w.as_ref())
            .map(|w| (w.flexible.to_f64_lossy(), w.discretionary.to_f64_lossy()))
            .unwrap_or((0.0, 0.0));
        let flex_target_t = housing
            .as_ref()
            .and_then(|months| months[m as usize].observation.flexible_demand_usd)
            .unwrap_or_else(|| {
                flex_targets_by_month
                    .get(m as usize)
                    .copied()
                    .unwrap_or(0.0)
            });
        // Identical inputs to `score_path`: surplus is the positive side of the
        // lifestyle gap `(flex + disc) − plan`; shortfall the positive side of
        // `plan − flex` (NOT counting discretionary).
        planned_flex.push(flex_target_t);
        realized_flex.push(flexible_f);
        realized_flex_plus_disc.push(flexible_f + discretionary_f);
        surplus_pos.push(((flexible_f + discretionary_f) - flex_target_t).max(0.0));
        flex_shortfall_pos.push((flex_target_t - flexible_f).max(0.0));
    }

    MonthlyProfile {
        cap,
        window: midlife,
        planned_flex,
        realized_flex,
        realized_flex_plus_disc,
        surplus_pos,
        flex_shortfall_pos,
    }
}

/// Walk the log for `MemberDeceased` events. If all household members have
/// died (`view.household().n_alive_members() == 0`), the household ended at
/// the last death — the death MONTH comes from that envelope, but terminal
/// WEALTH reads the final POST-DEBIT `portfolio.balance_f64()` (a36 Task 6b):
/// the death-turn terminal-tax `ExogenousDebit` (deemed disposition + rule B)
/// has already reduced the portfolio, so the bequest reflects the tax paid.
/// The event's `wealth_at_death` is PRE-tax (the sampler captured it before
/// the debit) and is no longer used for the wealth value.
///
/// Otherwise the household survives to horizon — terminal is
/// `portfolio.net_worth_f64()` at horizon (also post-debit).
///
/// NET WORTH, not investable balance (ADR 0074 Decision 3, inc3 Step B): the
/// estate includes owned-home equity (`home − mortgage`), the signed position the
/// audit threads here. With no home, `net_worth_f64 == balance_f64`, so every
/// pre-housing golden is byte-identical.
fn compute_lifespan_and_terminal_wealth(view: &SimView<'_>) -> (u32, f64) {
    let horizon = view.horizon();
    let horizon_len = horizon.len_months();
    let n_alive = view.household().n_alive_members();
    let terminal_wealth = view.portfolio().net_worth_f64();

    if n_alive > 0 {
        // Household survives the horizon.
        return (horizon_len, terminal_wealth);
    }

    // Household ended. Walk the log, find the latest MemberDeceased MONTH.
    let mut latest_month: Option<u32> = None;
    for env in view.log().iter() {
        if env.variant != plan::codec::household::MEMBER_DECEASED_VARIANT {
            continue;
        }
        // Decode-gate to confirm it is a well-formed MemberDeceased (defensive
        // — codec dispatch should not let bad envelopes through, but scoring
        // is read-side and must be robust). The pre-tax `wealth_at_death`
        // payload is intentionally ignored (Task 6b reads the portfolio).
        let Ok(plan::HouseholdEvent::MemberDeceased { .. }) = plan::codec::household::decode(env)
        else {
            continue;
        };
        let m = env.occurred_at.months_since(horizon.start_at);
        match latest_month {
            None => latest_month = Some(m),
            Some(cur_m) if m >= cur_m => latest_month = Some(m),
            _ => {}
        }
    }

    // Death month from the latest event; terminal wealth from the post-debit
    // portfolio. Fallback to the horizon month if no death event was found.
    (latest_month.unwrap_or(horizon_len), terminal_wealth)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Integration-level score_path tests: empty path, no withdrawals,
    /// household survives → shortfall = 0 (no essential expenses scheduled),
    /// lifespan = horizon, terminal = portfolio balance.
    #[test]
    fn empty_path_with_surviving_household_yields_horizon_lifespan() {
        use cashflow::CashflowState;
        use domain::country::CountryCode;
        use domain::currency::{Currency, USD};
        use domain::id::{EventId, HouseholdId, MemberId};
        use domain::sex::Sex;
        use domain::time::{Date, TimeRange, Timestamp};
        use events::{Actor, EventLog, SystemActor};
        use market::MarketState;
        use plan::{HouseholdEvent, PersonEvent, build_event, build_person_event};
        use preference::PreferenceSnapshot;
        use sim::HouseholdSnapshot;
        use sim::PortfolioState;

        let mut log = EventLog::in_memory();
        let actor = Actor::System(SystemActor::InitialPlanIngest);
        let founding_ts = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let hh = HouseholdId::new();
        let alice = MemberId::new();
        log.append(build_event(
            &HouseholdEvent::Founded {
                id: hh,
                founding_member: alice,
            },
            EventId::new(),
            founding_ts,
            actor.clone(),
        ))
        .unwrap();
        log.append(build_person_event(
            &PersonEvent::Birthed {
                id: alice,
                dob: Date::from_ymd(1966, 1, 1).unwrap(),
                citizenship: vec![CountryCode::CA],
                sex: Sex::Female,
            },
            EventId::new(),
            founding_ts,
            actor,
        ))
        .unwrap();

        let portfolio = PortfolioState::new(500_000.0, 0.6);
        let market = MarketState::empty();
        let cashflow = CashflowState::empty();
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let horizon = TimeRange::new(founding_ts, 12);
        let pref = PreferenceSnapshot {
            discretionary_spending_floor: Some(Currency::<USD>::new(rust_decimal::Decimal::new(
                50_000, 0,
            ))),
            ..PreferenceSnapshot::default()
        };

        let tax = sim::TaxState::default();
        let view = SimView::new(
            &log, &portfolio, &market, &cashflow, &pref, &household, &tax, &horizon,
        );

        let p = score_path(&view);
        assert_eq!(p.lifespan_months, 12);
        let (same, periods) = score_path_with_essentials(&view);
        assert_eq!(same, p);
        assert_eq!(periods.len(), 12);
        assert!(
            periods
                .iter()
                .all(|p| p.need_usd == 0. && p.shortfall_usd == 0.)
        );
        // An empty log is not complete monthly withdrawal evidence. Do not
        // export a fabricated series of observed zero-funded months.
        assert!(
            crate::trade_value::observe(&view)
                .unwrap()
                .details
                .essential_periods
                .is_none()
        );
        assert!(
            (p.terminal_wealth - 500_000.0).abs() < 0.01,
            "terminal_wealth should equal portfolio balance when household survives"
        );
        // With an empty cashflow (no essential expense events), the
        // per-month essential target is 0, so essential_shortfall is 0
        // even with zero realized essential. Post-Phase-4 Task 0:
        // shortfall is measured against plan essential expense, not the
        // discretionary spending floor field.
        assert!(
            p.essential_shortfall.abs() < 0.01,
            "essential_shortfall should be 0 when no essential expenses are scheduled"
        );
    }

    #[test]
    fn household_ends_via_member_deceased_caps_lifespan() {
        use cashflow::CashflowState;
        use domain::currency::{Currency, USD};
        use domain::id::{EventId, HouseholdId, MemberId};
        use domain::sex::Sex;
        use domain::time::{Date, TimeRange, Timestamp};
        use events::{Actor, EventLog, SamplerId, SystemActor};
        use market::MarketState;
        use plan::{HouseholdEvent, PersonEvent, build_event, build_person_event};
        use preference::PreferenceSnapshot;
        use sim::HouseholdSnapshot;
        use sim::PortfolioState;

        let mut log = EventLog::in_memory();
        let init_actor = Actor::System(SystemActor::InitialPlanIngest);
        let sampler_actor = Actor::System(SystemActor::Sampler(SamplerId("mortality-test".into())));
        let founding_ts = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let death_ts = Timestamp::from_date(Date::from_ymd(2026, 7, 1).unwrap()); // 6 months in
        let hh = HouseholdId::new();
        let alice = MemberId::new();

        log.append(build_event(
            &HouseholdEvent::Founded {
                id: hh,
                founding_member: alice,
            },
            EventId::new(),
            founding_ts,
            init_actor.clone(),
        ))
        .unwrap();
        log.append(build_person_event(
            &PersonEvent::Birthed {
                id: alice,
                dob: Date::from_ymd(1940, 1, 1).unwrap(),
                citizenship: vec![],
                sex: Sex::Female,
            },
            EventId::new(),
            founding_ts,
            init_actor,
        ))
        .unwrap();
        log.append(plan::codec::household::encode(
            &HouseholdEvent::MemberDeceased {
                household: hh,
                member: alice,
                wealth_at_death: Currency::<USD>::new(rust_decimal::Decimal::new(300_000, 0)),
            },
            EventId::new(),
            death_ts,
            death_ts,
            sampler_actor,
        ))
        .unwrap();

        let portfolio = PortfolioState::new(500_000.0, 0.6);
        let market = MarketState::empty();
        let cashflow = CashflowState::empty();
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        // Sole member died → n_alive should be 0.
        assert_eq!(household.n_alive_members(), 0);

        let horizon = TimeRange::new(founding_ts, 12);
        let pref = PreferenceSnapshot {
            discretionary_spending_floor: Some(Currency::<USD>::new(rust_decimal::Decimal::new(
                40_000, 0,
            ))),
            ..PreferenceSnapshot::default()
        };
        let tax = sim::TaxState::default();
        let view = SimView::new(
            &log, &portfolio, &market, &cashflow, &pref, &household, &tax, &horizon,
        );

        let p = score_path(&view);
        assert_eq!(p.lifespan_months, 6, "household ends at month 6");
        // a36 Task 6b: terminal wealth is the FINAL POST-DEBIT portfolio
        // balance (which reflects the death-turn terminal-tax ExogenousDebit),
        // NOT the event's pre-tax `wealth_at_death`. Here the portfolio holds
        // 500,000 (no debit applied in this fixture) and the event recorded a
        // pre-tax 300,000 — the bequest must read the portfolio.
        assert!(
            (p.terminal_wealth - 500_000.0).abs() < 0.01,
            "terminal_wealth reads the post-debit portfolio balance, not the \
             event's pre-tax wealth_at_death"
        );
        // With an empty cashflow, no essential targets — shortfall is 0.
        // The lifespan-capping invariant (loop only over lived months)
        // remains intact and is still exercised by the lifespan check above.
        assert!(
            p.essential_shortfall.abs() < 0.01,
            "essential_shortfall is 0 when no essential expenses are scheduled"
        );
    }

    /// a36 Task 6b: when the household ends (n_alive == 0), terminal wealth
    /// reads the final POST-DEBIT portfolio balance — the value left after
    /// the death-turn terminal-tax `ExogenousDebit` — while the death MONTH
    /// is still taken from the latest `MemberDeceased`. This proves the
    /// bequest reflects the tax paid: pre-tax estate $1,000,000, terminal tax
    /// $250,000 debited → portfolio $750,000 is the post-tax bequest.
    #[test]
    fn terminal_wealth_reads_post_tax_estate_for_ended_household() {
        use cashflow::CashflowState;
        use domain::currency::{Currency, USD};
        use domain::id::{EventId, HouseholdId, MemberId};
        use domain::sex::Sex;
        use domain::time::{Date, TimeRange, Timestamp};
        use events::{Actor, EventLog, SamplerId, SystemActor};
        use market::MarketState;
        use plan::{HouseholdEvent, PersonEvent, build_event, build_person_event};
        use preference::PreferenceSnapshot;
        use sim::HouseholdSnapshot;
        use sim::PortfolioState;

        let mut log = EventLog::in_memory();
        let init_actor = Actor::System(SystemActor::InitialPlanIngest);
        let sampler_actor = Actor::System(SystemActor::Sampler(SamplerId("mortality-test".into())));
        let founding_ts = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let death_ts = Timestamp::from_date(Date::from_ymd(2026, 7, 1).unwrap()); // 6 months in
        let hh = HouseholdId::new();
        let alice = MemberId::new();

        log.append(build_event(
            &HouseholdEvent::Founded {
                id: hh,
                founding_member: alice,
            },
            EventId::new(),
            founding_ts,
            init_actor.clone(),
        ))
        .unwrap();
        log.append(build_person_event(
            &PersonEvent::Birthed {
                id: alice,
                dob: Date::from_ymd(1940, 1, 1).unwrap(),
                citizenship: vec![],
                sex: Sex::Female,
            },
            EventId::new(),
            founding_ts,
            init_actor,
        ))
        .unwrap();
        // Pre-tax wealth captured by the sampler at the death turn.
        log.append(plan::codec::household::encode(
            &HouseholdEvent::MemberDeceased {
                household: hh,
                member: alice,
                wealth_at_death: Currency::<USD>::new(rust_decimal::Decimal::new(1_000_000, 0)),
            },
            EventId::new(),
            death_ts,
            death_ts,
            sampler_actor,
        ))
        .unwrap();

        // Portfolio AFTER the death-turn terminal-tax debit: $1,000,000 estate
        // less $250,000 terminal tax = $750,000 post-tax bequest.
        let portfolio = PortfolioState::new(750_000.0, 0.6);
        let market = MarketState::empty();
        let cashflow = CashflowState::empty();
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        assert_eq!(household.n_alive_members(), 0);

        let horizon = TimeRange::new(founding_ts, 12);
        let pref = PreferenceSnapshot::default();
        let tax = sim::TaxState::default();
        let view = SimView::new(
            &log, &portfolio, &market, &cashflow, &pref, &household, &tax, &horizon,
        );

        let p = score_path(&view);
        // Death MONTH preserved from the event (6 months in).
        assert_eq!(p.lifespan_months, 6, "death month preserved from the event");
        // Terminal wealth is the POST-DEBIT portfolio, not the pre-tax event.
        assert!(
            (p.terminal_wealth - 750_000.0).abs() < 0.01,
            "terminal_wealth must be the post-tax estate (portfolio balance \
             {}), not the pre-tax wealth_at_death (1,000,000)",
            p.terminal_wealth
        );
    }

    /// `MonthlyProfile.realized_flex` is the realized FLEXIBLE-only withdrawal
    /// (`Withdrawal.flexible`), EXCLUDING discretionary. A fixture with
    /// non-zero discretionary pins it apart from `realized_flex_plus_disc`.
    #[test]
    fn realized_flex_excludes_discretionary() {
        use cashflow::CashflowState;
        use domain::country::CountryCode;
        use domain::currency::{Currency, USD};
        use domain::id::{EventId, HouseholdId, MemberId};
        use domain::sex::Sex;
        use domain::time::{Date, TimeRange, Timestamp};
        use events::{Actor, EventLog, StrategyId, SystemActor};
        use market::MarketState;
        use plan::{HouseholdEvent, PersonEvent, build_event, build_person_event};
        use preference::PreferenceSnapshot;
        use rust_decimal::Decimal;
        use sim::action::{self, Action, WithdrawalDecision};
        use sim::{HouseholdSnapshot, PortfolioState};

        let founding_ts = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let hh = HouseholdId::new();
        let alice = MemberId::new();
        let init = Actor::System(SystemActor::InitialPlanIngest);
        let strat = Actor::System(SystemActor::Strategy(StrategyId("test".into())));

        let mut log = EventLog::in_memory();
        log.append(build_event(
            &HouseholdEvent::Founded {
                id: hh,
                founding_member: alice,
            },
            EventId::new(),
            founding_ts,
            init.clone(),
        ))
        .unwrap();
        log.append(build_person_event(
            &PersonEvent::Birthed {
                id: alice,
                dob: Date::from_ymd(1966, 1, 1).unwrap(),
                citizenship: vec![CountryCode::CA],
                sex: Sex::Female,
            },
            EventId::new(),
            founding_ts,
            init,
        ))
        .unwrap();
        // One month: flexible 700, discretionary 300.
        log.append(action::codec::encode(
            &Action::Withdrawal(WithdrawalDecision::single_account_default(
                Currency::<USD>::new(Decimal::ZERO),
                Currency::<USD>::new(Decimal::new(700, 0)),
                Currency::<USD>::new(Decimal::new(300, 0)),
            )),
            EventId::new(),
            founding_ts,
            founding_ts,
            strat,
        ))
        .unwrap();

        let portfolio = PortfolioState::new(500_000.0, 0.6);
        let market = MarketState::empty();
        let cashflow = CashflowState::empty();
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let horizon = TimeRange::new(founding_ts, 1);
        let pref = PreferenceSnapshot::default();
        let tax = sim::TaxState::default();
        let view = SimView::new(
            &log, &portfolio, &market, &cashflow, &pref, &household, &tax, &horizon,
        );

        let prof = monthly_profile_from_view(&view);
        assert!(
            (prof.realized_flex[0] - 700.0).abs() < 1e-9,
            "realized_flex must be flexible-only (700), got {}",
            prof.realized_flex[0]
        );
        assert!(
            (prof.realized_flex_plus_disc[0] - 1000.0).abs() < 1e-9,
            "realized_flex_plus_disc must include discretionary (1000), got {}",
            prof.realized_flex_plus_disc[0]
        );
    }

    #[test]
    fn midlife_window_months_maps_2036_2046_from_canonical_start() {
        // Canonical 2026-01 eval: Jan-2036 is month 120, Dec-2046 is month 251;
        // the half-open range is 120..252 = exactly 132 months.
        let d = chrono::NaiveDate::from_ymd_opt(2026, 1, 1).unwrap();
        let w = midlife_window_months(d);
        assert_eq!(w, 120..252, "got {w:?}");
        assert_eq!(w.end - w.start, 132);
        // Pin month-level inclusivity with an oracle independent of the `+1`
        // exclusive-bound arithmetic: a same-direction off-by-one must fail here.
        assert!(w.contains(&120), "2036-01 (first) must be in-window");
        assert!(w.contains(&251), "2046-12 (last) must be in-window");
        assert!(!w.contains(&252), "2047-01 must be out");
        assert!(!w.contains(&119), "2035-12 must be out");
    }

    #[test]
    fn midlife_window_months_clamps_and_empties_at_edges() {
        // Eval inside the window (2041-01): opens at month 0, still ends at Dec-2046.
        let mid = midlife_window_months(chrono::NaiveDate::from_ymd_opt(2041, 1, 1).unwrap());
        assert_eq!(mid.start, 0);
        assert_eq!(mid.end, (2046 - 2041) * 12 + 12); // 72 months: 2041-01..2046-12
        // Eval past the window (2050-01): empty range, so any path contributes 0.0.
        let past = midlife_window_months(chrono::NaiveDate::from_ymd_opt(2050, 1, 1).unwrap());
        assert!(past.is_empty(), "expected empty, got {past:?}");
    }

    #[test]
    fn nw_snapshot_month_oct_2040_from_eval_date() {
        // eval_date 2026-05 → (2040-2026)*12 + (10-5) = 168 + 5 = 173.
        let eval = chrono::NaiveDate::from_ymd_opt(2026, 5, 1).unwrap();
        assert_eq!(nw_snapshot_month(eval), 173);
        // Exactly Oct 2040 → 0.
        let oct = chrono::NaiveDate::from_ymd_opt(2040, 10, 1).unwrap();
        assert_eq!(nw_snapshot_month(oct), 0);
        // Past Oct 2040 → clamped to 0.
        let late = chrono::NaiveDate::from_ymd_opt(2041, 3, 1).unwrap();
        assert_eq!(nw_snapshot_month(late), 0);
    }

    #[test]
    fn parent_flex_target_terminates_on_donor_death() {
        // Two-member household conceptually: Primary (donor) + child1 (recipient).
        // Primary has a recurring gift to child1, $1000/mo, 2026-2055.
        // Primary dies 2030-06. Verify the cashflow projection caps the donor's
        // discretionary stream at the death timestamp, so flex_per_month is 0
        // from that stream after death.
        use cashflow::CashflowState;
        use cashflow::event::{CashflowEvent, Period};
        use cashflow::facet::{CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet};
        use cashflow::schedule::YearMonth;
        use cashflow::view::{CashflowView, MfnWindow};
        use domain::currency::{Currency, USD};
        use domain::id::{EventId, HouseholdId, MemberId, RecurringId};
        use domain::time::{Date, Timestamp};
        use events::{Actor, EventLog, SamplerId, SystemActor};
        use rust_decimal::Decimal;

        let primary = MemberId::new();
        let mut log = EventLog::in_memory();
        let actor = Actor::System(SystemActor::Sampler(SamplerId("test".into())));
        let facets = FacetBag {
            category: CategoryFacet::Discretionary,
            path_dependence: PathDependenceFacet::Independent,
            tax: TaxFacet::TaxFree,
            social_insurance: cashflow::SocialInsuranceFacet::None,
            currency: cashflow::CurrencyFacet::Usd,
        };

        let gift_ev = CashflowEvent::RecurringExpenseStarted {
            id: RecurringId::new(),
            category: "gift_to_child1".into(),
            payer: primary,
            amount_per_period: Currency::<USD>::new(Decimal::new(100_000, 2)),
            period: Period::Monthly,
            start: Date::from_ymd(2026, 1, 1).unwrap(),
            end: Some(Date::from_ymd(2055, 12, 31).unwrap()),
            facets,
            condition: cashflow::Condition::MemberAlive(primary),
        };
        let gift_env = cashflow::codec::encode(
            &gift_ev,
            EventId::new(),
            Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap()),
            Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap()),
            actor.clone(),
        );
        log.append(gift_env).unwrap();

        let death_ev = plan::HouseholdEvent::MemberDeceased {
            household: HouseholdId::new(),
            member: primary,
            wealth_at_death: Currency::<USD>::new(Decimal::ZERO),
        };
        let death_env = plan::build_event(
            &death_ev,
            EventId::new(),
            Timestamp::from_date(Date::from_ymd(2030, 6, 15).unwrap()),
            actor,
        );
        log.append(death_env).unwrap();

        let cashflow_state = CashflowState::from_log(&log);
        let origin = YearMonth::new(2026, 1).unwrap();
        let window = MfnWindow::from_origin(origin, 360);
        let view = CashflowView::new(&cashflow_state);
        let flex = view.flex_per_month(window);

        assert!(
            flex[0] > 999.0 && flex[0] < 1001.0,
            "month 0 (2026-01) flex should be ~$1000, got {}",
            flex[0]
        );
        let m_post = (2030 - 2026) * 12 + 6; // 2030-07
        assert!(
            flex[m_post].abs() < 1e-6,
            "month {} (2030-07) flex should be 0 after donor death; got {}",
            m_post,
            flex[m_post]
        );
        let m_late = (2050 - 2026) * 12;
        assert!(
            flex[m_late].abs() < 1e-6,
            "month {} (2050-01) flex should be 0; got {}",
            m_late,
            flex[m_late]
        );
    }
}
