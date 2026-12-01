//! Goal funding reconstruction (ADR 0076 increment 2c) — the strict-priority
//! waterfall that turns a completed path's *priority-blind realized flexible
//! lump* into per-goal [`PeriodFunding`] series, the input the increment-1
//! [`GoalUnit`](crate::goal::GoalUnit) scorers consume.
//!
//! ## The keystone constraint
//!
//! The simulator funds flexible spending as a single monthly lump
//! (`Withdrawal.flexible`) — it never decides "this dollar is for college, that
//! one for travel". Per-goal funding therefore cannot be *read* off the log; it
//! must be **reconstructed** at scoring time. The reconstruction is a
//! strict-priority waterfall: walk the goals from rank 1 down, and let each goal
//! draw its planned demand from the remaining realized pool before the next goal
//! sees a cent. A higher-priority goal is never starved by a lower one — which
//! is exactly the leximin preference ADR 0076 encodes, applied per path-month.
//!
//! ## Where the numbers come from
//!
//! - **Planned demand** per goal per month = the sum of that goal's bound
//!   flexible cashflow lines, valued in USD at the path's per-month FX rate.
//!   This reuses `CashflowView::sum_by_mfn` with a goal-specific predicate, so
//!   it is byte-identical machinery to `flex_per_month` — just filtered to the
//!   goal's lines (resolved via each line's originating
//!   `RecurringExpenseStarted` event id).
//!   ADR 0132 rental grades instead bind cumulative prerequisite lines, share
//!   one phase's rental budget and receive overlapping outcome credit. Their
//!   dollars must not be summed as independent household spending.
//! - **Realized pool** per month = `Withdrawal.flexible` (the priority-blind
//!   lump), the same series the flex-shortfall axis reads.
//!
//! ## Period granularity — uniform yearly
//!
//! The realized pool arrives monthly, so the waterfall *allocates* monthly; but
//! the goal scorers are **year-scoped** (housing's "no ≥2-year downsize",
//! travel's "trips per year", college's window), so the monthly slices are
//! aggregated into one [`PeriodFunding`] per `(claimant, calendar-year)` before
//! scoring. This matches the canonical spike's reducer and is uniform across
//! goals (the per-goal-granularity alternative was considered and dropped —
//! early childhood ties regardless). A goal contributes a year period only when
//! it is active that year (planned > 0).
//!
//! ## Module layout
//!
//! - [`plan`]: authored `GoalSpec`s → the priority-sorted [`GoalPlan`] roster.
//! - [`waterfall`]: the pure core — the waterfall itself, yearly aggregation,
//!   and the state-derived `own_and_hold` funding. Plain vectors in and out.
//! - [`bindings`]: log/`SimView` resolution — line-name → event-id joins, the
//!   realized pool, planned demand, the home-purchase signal.
//! - [`spending_null`]: the across-path per-goal spending null (ADR 0105).
//!
//! This `mod.rs` owns the per-path orchestration (resolve → waterfall →
//! aggregate → `own_and_hold` override) and the scoring API on top of it.

mod bindings;
mod plan;
mod spending_null;
mod waterfall;

pub use bindings::planned_flex_demand_by_priority;
pub use plan::{
    GoalBindingPlan, GoalPlan, OwnAndHoldSpec, RentGradePlan, RentPhaseId, goal_plans_from_specs,
};
pub use spending_null::{
    GoalLifecycle, GoalSpendingNull, GoalSpendingNullYear, PathGoalFunding,
    aggregate_goal_spending_null,
};
pub use waterfall::{GoalDemand, GoalYearFunding};

use crate::goal::PeriodFunding;
use bindings::{home_purchases, path_funding_inputs};
use sim::view::SimView;
use waterfall::{
    SliceFunding, aggregate_yearly, aggregate_yearly_keep_year, grade_funding,
    grade_funding_by_year, own_and_hold_funding, own_and_hold_funding_by_year,
};

/// Reconstruct yearly goal funding from already-resolved monthly cashflows.
/// Uses the same priority waterfall as event-log scoring. Demands must be in
/// priority order and have one entry per pool month; this never credits more
/// spending than the realized flexible pool. Housing ownership requires a
/// separate state-based score and is not inferred here.
pub fn goal_funding_from_monthly(
    pool: &[f64],
    demands: &[GoalDemand],
    years: &[i32],
) -> Vec<Vec<PeriodFunding>> {
    assert_eq!(pool.len(), years.len());
    assert!(
        demands
            .iter()
            .all(|g| g.claimants.iter().all(|(_, d)| d.len() == pool.len()))
    );
    waterfall::waterfall(pool, demands)
        .iter()
        .map(|slices| aggregate_yearly(slices, years))
        .collect()
}

/// Native claimant periods and calendar-year totals from one waterfall pass.
pub struct MonthlyGoalFunding {
    pub periods: Vec<PeriodFunding>,
    pub years: Vec<GoalYearFunding>,
}

pub fn goal_funding_details_from_monthly(
    pool: &[f64],
    demands: &[GoalDemand],
    years: &[i32],
) -> Vec<MonthlyGoalFunding> {
    assert_eq!(pool.len(), years.len());
    assert!(
        demands
            .iter()
            .all(|g| g.claimants.iter().all(|(_, d)| d.len() == pool.len()))
    );
    waterfall::waterfall(pool, demands)
        .iter()
        .map(|slices| MonthlyGoalFunding {
            periods: aggregate_yearly(slices, years),
            years: aggregate_yearly_keep_year(slices, years),
        })
        .collect()
}

/// Shared per-path orchestration behind [`goal_funding_for_path`] and
/// [`goal_funding_by_year_for_path`]: resolve the path inputs once, run the
/// waterfall once, then apply the caller's yearly aggregation and (for
/// `own_and_hold` goals) its state-derived override. The two public entry
/// points differ only in whether the yearly fold keeps the calendar-year label.
fn funding_for_path_with<T>(
    view: &SimView<'_>,
    goals: &[GoalPlan],
    cap: u32,
    aggregate: impl Fn(&[SliceFunding], &[i32]) -> T,
    own_and_hold: impl Fn(&OwnAndHoldSpec, Option<(i32, u8)>, &[i32]) -> T,
    grade: impl Fn(&OwnAndHoldSpec, Option<(i32, u8)>, &[i32], &[SliceFunding]) -> T,
    observed: impl Fn(Vec<GoalYearFunding>) -> T,
) -> Vec<T> {
    let mut inputs = path_funding_inputs(view, goals, cap);
    let housing = crate::housing_path::observed(view, cap as usize);
    if housing.is_some() {
        // The discrete housing budget was funded in essentials. Its old rent
        // premium streams cannot also claim the flexible pool.
        for (g, d) in goals.iter().zip(&mut inputs.demands) {
            if g.own_and_hold.is_some() || g.grade_own.is_some() {
                d.claimants.clear();
            }
        }
    }
    let slices = waterfall::waterfall(&inputs.pool, &inputs.demands);
    let mut out: Vec<T> = slices
        .iter()
        .map(|g| aggregate(g, &inputs.year_of_month))
        .collect();
    // `own_and_hold` goals score from sim STATE (the per-path home-ownership
    // trajectory), not the flexible-spending waterfall (which gives them an empty
    // slice — they bind no flexible line): REPLACE their slices. ADR 0119 GRADE
    // goals score from BOTH — the rent-premium waterfall merged with the
    // ownership trajectory: MERGE their slices.
    if goals
        .iter()
        .any(|g| g.own_and_hold.is_some() || g.grade_own.is_some())
    {
        let purchases = home_purchases(view);
        // Each ownership-scored goal reads ONLY its own phase's purchase (ADR
        // 0120): the phase is the goal id's stem (`{phase}_own` /
        // `{phase}_grade_r{n}`) — the family home sold at the downsize must
        // not credit an empty-nest goal.
        let phase_purchase = |id: &str| -> Option<(i32, u8)> {
            let phase = id
                .strip_suffix("_own")
                .or_else(|| id.rsplit_once("_grade_r").map(|(p, _)| p))?;
            purchases.get(phase).copied()
        };
        for (i, g) in goals.iter().enumerate() {
            if let Some(months) = &housing {
                if let Some(spec) = g.own_and_hold.as_ref().or(g.grade_own.as_ref()) {
                    let id = g.goal.id.as_str();
                    let phase = id
                        .strip_suffix("_own")
                        .or_else(|| id.rsplit_once("_grade_r").map(|(p, _)| p))
                        .expect("housing goal phase missing");
                    out[i] = observed(crate::housing_path::funding_by_year(
                        spec,
                        phase,
                        g.own_and_hold.is_some(),
                        months,
                        &inputs.year_of_month,
                    ));
                    continue;
                }
            }
            if let Some(spec) = &g.own_and_hold {
                let purchase = phase_purchase(g.goal.id.as_str());
                out[i] = own_and_hold(spec, purchase, &inputs.year_of_month);
            } else if let Some(spec) = &g.grade_own {
                let purchase = phase_purchase(g.goal.id.as_str());
                out[i] = grade(spec, purchase, &inputs.year_of_month, &slices[i]);
            }
        }
    }
    out
}

/// Reconstruct per-goal [`PeriodFunding`] for one completed path via the
/// strict-priority waterfall. `goals` must be priority-sorted (use
/// [`goal_plans_from_specs`]); the returned `Vec` is aligned to it, one
/// `Vec<PeriodFunding>` per goal. `cap` is the path's lived month count
/// (`lifespan.min(horizon)`, i.e. `PathScore.lifespan_months`).
pub fn goal_funding_for_path(
    view: &SimView<'_>,
    goals: &[GoalPlan],
    cap: u32,
) -> Vec<Vec<PeriodFunding>> {
    funding_for_path_with(
        view,
        goals,
        cap,
        aggregate_yearly,
        own_and_hold_funding,
        grade_funding,
        |years| {
            years
                .into_iter()
                .map(|y| PeriodFunding {
                    funded: y.funded,
                    planned: y.planned,
                    claimant: None,
                })
                .collect()
        },
    )
}

/// Per-goal, per-calendar-year funding for one completed path (ADR 0105). Same
/// waterfall as [`goal_funding_for_path`], but the yearly fold keeps the year
/// label and sums across claimant slices (the spending null is at goal level,
/// not per claimant). `own_and_hold` goals are overridden with the ownership
/// trajectory, exactly as in [`goal_funding_for_path`]. Returned `Vec` is aligned
/// to `goals` (priority order); each goal's years are ascending.
pub fn goal_funding_by_year_for_path(
    view: &SimView<'_>,
    goals: &[GoalPlan],
    cap: u32,
) -> Vec<Vec<GoalYearFunding>> {
    funding_for_path_with(
        view,
        goals,
        cap,
        aggregate_yearly_keep_year,
        own_and_hold_funding_by_year,
        grade_funding_by_year,
        |years| years,
    )
}

/// One waterfall pass retaining both claimant-level scoring periods and
/// calendar-year reports. Year totals cannot replace claimant periods: doing
/// that would change the meaning of college/other claimant-scoped goals.
pub struct GoalPathEvidence {
    pub scores: Vec<f64>,
    /// These use native goal units; housing outcomes are not cash spending.
    pub funded_planned: Vec<(f64, f64)>,
    pub years: Vec<Vec<GoalYearFunding>>,
}

pub fn goal_evidence_for_path(
    view: &SimView<'_>,
    goals: &[GoalPlan],
    cap: u32,
) -> GoalPathEvidence {
    let with_periods = |years: Vec<GoalYearFunding>| {
        let periods = years
            .iter()
            .map(|y| PeriodFunding {
                funded: y.funded,
                planned: y.planned,
                claimant: None,
            })
            .collect();
        (periods, years)
    };
    let rows = funding_for_path_with(
        view,
        goals,
        cap,
        |slices, years| {
            (
                aggregate_yearly(slices, years),
                aggregate_yearly_keep_year(slices, years),
            )
        },
        |spec, purchase, years| with_periods(own_and_hold_funding_by_year(spec, purchase, years)),
        |spec, purchase, years, slices| {
            with_periods(grade_funding_by_year(spec, purchase, years, slices))
        },
        with_periods,
    );
    GoalPathEvidence {
        scores: goals
            .iter()
            .zip(&rows)
            .map(|(g, (periods, _))| g.goal.unit.score_path(periods))
            .collect(),
        funded_planned: rows
            .iter()
            .map(|(periods, _)| {
                periods.iter().fold((0., 0.), |(f, p), period| {
                    (f + period.funded, p + period.planned)
                })
            })
            .collect(),
        years: rows.into_iter().map(|(_, years)| years).collect(),
    }
}

/// Per-path **native goal scores** for one completed path — one `[0,1]`
/// fraction-of-goal-achieved per goal, aligned to `goals` (priority order). The
/// retained full-distribution datum (ADR 0076 Decision 1, br5enh): a lean `f64`
/// per goal per path, from which any tail lens is an offline reslice. Runs the
/// waterfall ([`goal_funding_for_path`]) then the increment-1 unit scorer.
pub fn goal_scores_for_path(view: &SimView<'_>, goals: &[GoalPlan], cap: u32) -> Vec<f64> {
    let funding = goal_funding_for_path(view, goals, cap);
    goals
        .iter()
        .zip(funding.iter())
        .map(|(g, periods)| g.goal.unit.score_path(periods))
        .collect()
}

/// Full-distribution **goal scorecard**: aggregate a path-major matrix of
/// retained per-path native scores (`per_path[path][goal]`, each row from
/// [`goal_scores_for_path`]) into one [`GoalScoreStat`] per goal, over the `tail`
/// path indices. Pass the full `0..n` index set for the full-distribution
/// default (the ADR 0076 report basis); a worst-tail subset is the offline lens.
/// Output is aligned to `goals` (priority order) — exactly what
/// [`leximin_compare`]/[`co_optimal`] consume.
///
/// [`GoalScoreStat`]: crate::goal::GoalScoreStat
/// [`leximin_compare`]: crate::goal::leximin_compare
/// [`co_optimal`]: crate::goal::co_optimal
pub fn goal_scorecard(
    goals: &[GoalPlan],
    per_path: &[Vec<f64>],
    tail: &[usize],
) -> Vec<crate::goal::GoalScoreStat> {
    goals
        .iter()
        .enumerate()
        .map(|(gi, g)| {
            let scores: Vec<f64> = per_path.iter().map(|row| row[gi]).collect();
            crate::goal::aggregate_scores(g.goal.id.clone(), &scores, tail)
        })
        .collect()
}

/// The full-distribution tail: every path index `0..n`. The ADR 0076 default
/// report basis (tail = 1.0) — worst-tail conditioning is an offline reslice.
pub fn all_paths(n: usize) -> Vec<usize> {
    (0..n).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use plan_loader::schema::{GoalSpec, GoalUnitYaml};

    /// End-to-end through a real `SimView`: two flexible lines bound to two
    /// goals, a realized flexible pool that under-funds their combined demand.
    /// Proves (a) line-name → `EventId` resolution off `view.log()`, (b)
    /// per-goal planned demand read through the same FX-valued schedule view as
    /// `flex_per_month`, and (c) the strict-priority starvation: rank 1 is fully
    /// funded, rank 2 takes only the residual.
    #[test]
    fn goal_funding_for_path_resolves_lines_and_applies_priority() {
        use cashflow::CashflowState;
        use cashflow::codec::encode as cf_encode;
        use cashflow::event::{CashflowEvent, Period};
        use cashflow::facet::{CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet};
        use domain::country::CountryCode;
        use domain::currency::{Currency, USD};
        use domain::id::{EventId, HouseholdId, MemberId, RecurringId};
        use domain::sex::Sex;
        use domain::time::{Date, TimeRange, Timestamp};
        use events::{Actor, EventLog, StrategyId, SystemActor};
        use market::MarketState;
        // `::plan` = the extern crate (the local `plan` submodule shadows it here).
        use ::plan::{HouseholdEvent, PersonEvent, build_event, build_person_event};
        use preference::PreferenceSnapshot;
        use rust_decimal::Decimal;
        use sim::action::{self, Action, WithdrawalDecision};
        use sim::{HouseholdSnapshot, PortfolioState};

        let founding_ts = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let hh = HouseholdId::new();
        let alice = MemberId::new();
        let init = Actor::System(SystemActor::InitialPlanIngest);
        let strat = Actor::System(SystemActor::Strategy(StrategyId("test".into())));

        // One combined log — exactly the production shape (the runner builds the
        // CashflowState from the same log it scores).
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
            init.clone(),
        ))
        .unwrap();

        // Two flexible (Discretionary) USD lines: "alpha" $500/mo, "beta" $400/mo.
        let flex_facets = FacetBag {
            category: CategoryFacet::Discretionary,
            path_dependence: PathDependenceFacet::Independent,
            tax: TaxFacet::TaxFree,
            social_insurance: cashflow::SocialInsuranceFacet::None,
            currency: cashflow::CurrencyFacet::Usd,
        };
        for (name, amt) in [("alpha", 500i64), ("beta", 400i64)] {
            log.append(cf_encode(
                &CashflowEvent::RecurringExpenseStarted {
                    id: RecurringId::new(),
                    category: name.into(),
                    payer: alice,
                    amount_per_period: Currency::<USD>::new(Decimal::new(amt, 0)),
                    period: Period::Monthly,
                    start: Date::from_ymd(2026, 1, 1).unwrap(),
                    end: Some(Date::from_ymd(2026, 12, 31).unwrap()),
                    condition: cashflow::Condition::MemberAlive(alice),
                    facets: flex_facets.clone(),
                },
                EventId::new(),
                founding_ts,
                founding_ts,
                init.clone(),
            ))
            .unwrap();
        }

        // Realized flexible pool $700/mo (< $900 combined demand).
        let month_ts = |m: u32| {
            let total = m as i32;
            let y = 2026 + total / 12;
            let mo = (total % 12) + 1;
            Timestamp::from_date(Date::from_ymd(y, mo as u32, 1).unwrap())
        };
        for m in 0..12u32 {
            log.append(action::codec::encode(
                &Action::Withdrawal(WithdrawalDecision::single_account_default(
                    Currency::<USD>::new(Decimal::ZERO),
                    Currency::<USD>::new(Decimal::new(700, 0)),
                    Currency::<USD>::new(Decimal::ZERO),
                )),
                EventId::new(),
                month_ts(m),
                month_ts(m),
                strat.clone(),
            ))
            .unwrap();
        }

        let cashflow = CashflowState::from_log(&log);
        let portfolio = PortfolioState::new(500_000.0, 0.6);
        let market = MarketState::empty();
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let horizon = TimeRange::new(founding_ts, 12);
        let pref = PreferenceSnapshot::default();
        let tax = sim::TaxState::default();
        let view = SimView::new(
            &log, &portfolio, &market, &cashflow, &pref, &household, &tax, &horizon,
        );

        // alpha rank 1, beta rank 2 — both continuous goals.
        let specs = vec![
            GoalSpec {
                grade_own: None,
                rent_grade: None,
                natural_unit: None,
                id: "alpha".into(),
                priority: 1,
                jnd: 0.03,
                unit: GoalUnitYaml::FractionOfCostFunded,
                binds: vec![plan_loader::schema::GoalBinding {
                    claimant: None,
                    lines: vec!["alpha".into()],
                    ..Default::default()
                }],
                group: None,
                label: None,
                description: None,
            },
            GoalSpec {
                grade_own: None,
                rent_grade: None,
                natural_unit: None,
                id: "beta".into(),
                priority: 2,
                jnd: 0.03,
                unit: GoalUnitYaml::FractionOfCostFunded,
                binds: vec![plan_loader::schema::GoalBinding {
                    claimant: None,
                    lines: vec!["beta".into()],
                    ..Default::default()
                }],
                group: None,
                label: None,
                description: None,
            },
        ];
        let goals = goal_plans_from_specs(&specs);
        let out = goal_funding_for_path(&view, &goals, 12);
        let evidence = goal_evidence_for_path(&view, &goals, 12);
        assert_eq!(evidence.scores, vec![1., 0.5]);
        assert_eq!(
            evidence.funded_planned,
            vec![(6000., 6000.), (2400., 4800.)]
        );
        assert_eq!(
            evidence.years,
            goal_funding_by_year_for_path(&view, &goals, 12)
        );

        assert_eq!(out.len(), 2);
        // 12 months all in calendar year 2026 → one yearly period per goal.
        assert_eq!(out[0].len(), 1, "alpha: one calendar-year period");
        assert_eq!(out[1].len(), 1, "beta: one calendar-year period");
        // Rank 1 (alpha) fully funded: pool 700 >= demand 500, summed 12×.
        assert!(
            (out[0][0].planned - 6_000.0).abs() < 1e-6,
            "alpha planned {}",
            out[0][0].planned
        );
        assert!(
            (out[0][0].funded - 6_000.0).abs() < 1e-6,
            "alpha funded {}",
            out[0][0].funded
        );
        // Rank 2 (beta) starved: only the 700-500 = 200 residual of its 400 plan.
        assert!(
            (out[1][0].planned - 4_800.0).abs() < 1e-6,
            "beta planned {}",
            out[1][0].planned
        );
        assert!(
            (out[1][0].funded - 2_400.0).abs() < 1e-6,
            "beta funded {}",
            out[1][0].funded
        );
        // And the increment-1 scorer turns that into native scores: alpha 1.0,
        // beta 0.5 (2400/4800 dollar-weighted).
        assert!((goals[0].goal.unit.score_path(&out[0]) - 1.0).abs() < 1e-9);
        assert!((goals[1].goal.unit.score_path(&out[1]) - 0.5).abs() < 1e-9);

        // Annual reporting combines claimant amounts, but scoring must retain
        // both claimant identities. Treating the annual total as a single
        // anonymous claimant would change this goal's meaning.
        let mut college = specs[0].clone();
        college.id = "college".into();
        college.unit = GoalUnitYaml::FractionOfClaimantsCleared {
            clear_threshold: 0.5,
            claimants: 2,
        };
        college.binds = ["alpha", "beta"]
            .iter()
            .enumerate()
            .map(|(i, line)| plan_loader::schema::GoalBinding {
                claimant: Some(i as u32),
                lines: vec![(*line).into()],
                ..Default::default()
            })
            .collect();
        let claimant_goals = goal_plans_from_specs(&[college]);
        let claimant_periods = goal_funding_for_path(&view, &claimant_goals, 12);
        let evidence = goal_evidence_for_path(&view, &claimant_goals, 12);
        assert_eq!(claimant_periods[0].len(), 2);
        assert_eq!(evidence.years[0].len(), 1);
        assert_eq!(evidence.scores, vec![1.]);
        assert_eq!(
            evidence.scores,
            goal_scores_for_path(&view, &claimant_goals, 12)
        );

        // Reinterpret the same log's $500 + $400 as marginal rental upgrades.
        // Grade 2 needs $900 cumulative and receives $700, not just its own
        // $400 increment. The line/event join is shared by both scoring APIs.
        let mut rental_specs = specs;
        for (i, spec) in rental_specs.iter_mut().enumerate() {
            spec.rent_grade = Some(plan_loader::schema::RentGradeYaml {
                phase: "family".into(),
                cumulative_lines: ["alpha", "beta"][..=i]
                    .iter()
                    .map(|s| s.to_string())
                    .collect(),
            });
        }
        let rental_goals = goal_plans_from_specs(&rental_specs);
        let out = goal_funding_for_path(&view, &rental_goals, 12);
        assert_eq!((out[0][0].funded, out[0][0].planned), (6000.0, 6000.0));
        assert_eq!((out[1][0].funded, out[1][0].planned), (8400.0, 10800.0));
        let yearly = goal_funding_by_year_for_path(&view, &rental_goals, 12);
        let evidence = goal_evidence_for_path(&view, &rental_goals, 12);
        assert_eq!(evidence.years, yearly);
        let report =
            crate::trade_value::observe(&view, 0., &evidence.funded_planned, &evidence.scores)
                .unwrap()
                .with_goal_years(&rental_goals, evidence.years);
        assert!(
            report
                .goal_funding_by_year
                .unwrap()
                .iter()
                .all(|g| g.overlapping_credit)
        );
        assert_eq!(
            (yearly[1][0].funded, yearly[1][0].planned),
            (8400.0, 10800.0)
        );

        let window = cashflow::view::MfnWindow::from_origin(
            cashflow::schedule::YearMonth::new(2026, 1).unwrap(),
            12,
        );
        let scored = view.cashflow_scored();
        let tranches = planned_flex_demand_by_priority(&scored, &log, window, &rental_goals);
        assert_eq!(
            tranches,
            vec![vec![500.0; 12], vec![400.0; 12], vec![0.0; 12]]
        );
        let mut reversed = rental_goals.clone();
        reversed.reverse();
        let tranches = planned_flex_demand_by_priority(&scored, &log, window, &reversed);
        assert_eq!(
            tranches,
            vec![vec![900.0; 12], vec![0.0; 12], vec![0.0; 12]]
        );
        // Removing the lower goal preserves all prerequisites, with nothing
        // duplicated in the unbound catch-all tranche.
        let tranches = planned_flex_demand_by_priority(&scored, &log, window, &reversed[..1]);
        assert_eq!(tranches, vec![vec![900.0; 12], vec![0.0; 12]]);
    }

    /// The full-distribution scorecard aggregates a path×goal matrix into one
    /// GoalScoreStat per goal: full-distribution mean (tail = all paths) with SE,
    /// in priority order. A worst-tail subset is a reslice of the SAME retained
    /// scores (no re-simulation), here pulling the lower scores only.
    #[test]
    fn scorecard_aggregates_full_distribution_and_supports_tail_reslice() {
        let specs = vec![
            GoalSpec {
                grade_own: None,
                rent_grade: None,
                natural_unit: None,
                id: "housing".into(),
                priority: 1,
                jnd: 0.03,
                unit: GoalUnitYaml::FractionOfCostFunded,
                binds: vec![plan_loader::schema::GoalBinding {
                    claimant: None,
                    lines: vec!["rent_premium".into()],
                    ..Default::default()
                }],
                group: None,
                label: None,
                description: None,
            },
            GoalSpec {
                grade_own: None,
                rent_grade: None,
                natural_unit: None,
                id: "travel".into(),
                priority: 2,
                jnd: 0.045,
                unit: GoalUnitYaml::FractionOfCostFunded,
                binds: vec![plan_loader::schema::GoalBinding {
                    claimant: None,
                    lines: vec!["trip_premium".into()],
                    ..Default::default()
                }],
                group: None,
                label: None,
                description: None,
            },
        ];
        let goals = goal_plans_from_specs(&specs);
        // 4 paths × 2 goals. housing scores high, travel mixed.
        let per_path = vec![
            vec![1.0, 0.2],
            vec![0.9, 0.8],
            vec![1.0, 0.4],
            vec![0.8, 0.6],
        ];
        let full = all_paths(per_path.len());
        let card = goal_scorecard(&goals, &per_path, &full);
        assert_eq!(card.len(), 2);
        assert_eq!(card[0].score.goal().as_str(), "housing");
        // full-distribution means
        assert!((card[0].score.value() - 0.925).abs() < 1e-9);
        assert!((card[1].score.value() - 0.5).abs() < 1e-9);
        assert!(card[0].se > 0.0 && card[1].se > 0.0);

        // Worst-tail lens = the two lowest-travel paths (indices 0, 2): a pure
        // reslice, no re-scoring.
        let tail = vec![0usize, 2usize];
        let tail_card = goal_scorecard(&goals, &per_path, &tail);
        assert!((tail_card[1].score.value() - 0.3).abs() < 1e-9); // (0.2+0.4)/2
    }
}
