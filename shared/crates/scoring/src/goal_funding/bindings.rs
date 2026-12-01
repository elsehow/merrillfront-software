//! Path-input resolution: everything that reads the event log / `SimView` —
//! line-name → event-id joins, the realized flexible pool, per-goal planned
//! demand, and the logged home-ownership signal. The pure waterfall
//! (`waterfall`) never sees a log; it consumes the vectors resolved here.

use super::plan::GoalPlan;
use super::waterfall::GoalDemand;
use cashflow::schedule::YearMonth;
use cashflow::view::MfnWindow;
use domain::id::EventId;
use sim::view::SimView;
use std::collections::{BTreeMap, HashMap, HashSet};

/// The per-path inputs the strict-priority waterfall needs: per-goal planned
/// demand, the realized flexible pool, and the lived month → calendar-year map.
/// Resolved once from the completed path.
pub(super) struct PathFundingInputs {
    pub(super) demands: Vec<GoalDemand>,
    pub(super) pool: Vec<f64>,
    pub(super) year_of_month: Vec<i32>,
}

/// Resolve [`PathFundingInputs`] for one completed path. `goals` must be
/// priority-sorted (use [`goal_plans_from_specs`](super::goal_plans_from_specs));
/// `demands` is aligned to it.
pub(super) fn path_funding_inputs(
    view: &SimView<'_>,
    goals: &[GoalPlan],
    cap: u32,
) -> PathFundingInputs {
    let cap_u = cap as usize;

    // Resolve each goal's line names to THIS path's `RecurringExpenseStarted`
    // event ids (regenerated per path). A line name may start more than once
    // (restarts) → a set of ids per name.
    let line_events = line_name_to_event_ids(view);

    // Window + per-month FX-valued schedule view, mirroring `score_path`.
    let horizon = view.horizon();
    let start_date = horizon.start_at.date();
    let window_origin = YearMonth::new(start_date.year(), start_date.month())
        .expect("horizon start year/month form a valid YearMonth");
    let window = MfnWindow::from_origin(window_origin, cap_u);
    let scored = view.cashflow_scored();

    // Realized flexible pool per lived month — the priority-blind lump.
    let withdrawals = view.collect_withdrawals_by_month();
    let pool: Vec<f64> = (0..cap_u)
        .map(|m| {
            withdrawals
                .get(m)
                .and_then(|w| w.as_ref())
                .map(|w| w.flexible.to_f64_lossy())
                .unwrap_or(0.0)
        })
        .collect();

    // Per-goal planned demand, per claimant slice, over `0..cap`.
    let demands: Vec<GoalDemand> = goals
        .iter()
        .map(|g| {
            let planned_for = |lines: &[String]| {
                let ids: HashSet<EventId> = lines
                    .iter()
                    .flat_map(|ln| line_events.get(ln).into_iter().flatten().copied())
                    .collect();
                // Same machinery as `flex_per_month`, filtered to this
                // slice's source events (the `is_flex` guard is belt-and-
                // suspenders; the compiler already rejects non-flexible
                // bindings).
                scored.sum_by_mfn(window, |f| f.is_flex() && ids.contains(&f.source_event))
            };
            GoalDemand {
                claimants: match &g.rent_grade {
                    Some(rent) => vec![(None, planned_for(&rent.cumulative_lines))],
                    None => g
                        .bindings
                        .iter()
                        .map(|b| (b.claimant, planned_for(&b.lines)))
                        .collect(),
                },
                rent_phase: g.rent_grade.as_ref().map(|r| r.phase.clone()),
            }
        })
        .collect();

    // Uniform YEARLY scoring granularity (ADR 0076): the goal
    // scorers are year-scoped — housing's "no ≥2-year downsize", travel's "trips
    // per year", college's window. Map each lived month to its calendar year so
    // the per-month waterfall slices aggregate into per-(claimant, year) periods.
    let start_year = start_date.year();
    let start_month0 = start_date.month() as usize - 1; // 0-based
    let year_of_month: Vec<i32> = (0..cap_u)
        .map(|m| start_year + ((start_month0 + m) / 12) as i32)
        .collect();

    PathFundingInputs {
        demands,
        pool,
        year_of_month,
    }
}

/// Per-phase `(calendar year, ladder rung)` of the household's home purchases
/// on this path — empty if it never bought. SOURCE: the
/// `housing_imputed_rent_{phase}_r{n}` dividend stream — registered exactly
/// once per purchase, at the realized (flexible-start) purchase turn — is the
/// logged ownership signal; `{phase}` names the `housing_needs` phase the home
/// serves and `_r{n}` carries WHICH ladder rung was bought (ADR 0118/0120: a
/// buy world purchases per GRADED PHASE — family, then the empty-nest
/// downsize — and each phase's goals read only their own phase's purchase).
/// (`Action::SetHousingPosition` is applied to portfolio state but NOT
/// appended to the event log, so it is not readable from a `SimView`; the
/// dividend's registration turn is the faithful proxy.)
pub(super) fn home_purchases(view: &SimView<'_>) -> BTreeMap<String, (i32, u8)> {
    let mut earliest: BTreeMap<String, (i32, u8)> = BTreeMap::new();
    for env in view.log().iter() {
        if env.variant != "CashflowEvent::RecurringIncomeStarted" {
            continue;
        }
        if let Ok(cashflow::CashflowEvent::RecurringIncomeStarted { category, .. }) =
            cashflow::codec::decode(env)
        {
            if let Some(rest) = category.as_str().strip_prefix("housing_imputed_rent_") {
                let Some((phase, n)) = rest.rsplit_once("_r") else {
                    continue;
                };
                let Ok(rung) = n.parse::<u8>() else { continue };
                let y = env.occurred_at.date().year();
                earliest
                    .entry(phase.to_string())
                    .and_modify(|e| {
                        if y < e.0 {
                            *e = (y, rung);
                        }
                    })
                    .or_insert((y, rung));
            }
        }
    }
    earliest
}

/// Build `line name → [event id]` from the path log's `RecurringExpenseStarted`
/// envelopes. The expense's `name` is stored as the event's `category` string
/// (`plan-loader` compiles `category: SmolStr::new(&e.name)`), and a realized
/// flow's `source_event` is that envelope's id — so this map is the join key
/// between a goal's bound line names and the schedule's flows.
fn line_name_to_event_ids(view: &SimView<'_>) -> HashMap<String, Vec<EventId>> {
    line_name_to_event_ids_from_log(view.log())
}

/// `line name → [event id]` resolved directly off an [`events::EventLog`] (the
/// construction-time variant of [`line_name_to_event_ids`], which takes a
/// per-path `SimView`). Used by [`planned_flex_demand_by_priority`] to split
/// the strategy's flexible schedule by goal before any path runs.
fn line_name_to_event_ids_from_log(log: &events::EventLog) -> HashMap<String, Vec<EventId>> {
    let mut map: HashMap<String, Vec<EventId>> = HashMap::new();
    for env in log.iter() {
        if env.variant != "CashflowEvent::RecurringExpenseStarted" {
            continue;
        }
        let Ok(cashflow::event::CashflowEvent::RecurringExpenseStarted { category, .. }) =
            cashflow::codec::decode(env)
        else {
            continue;
        };
        map.entry(category.to_string()).or_default().push(env.id);
    }
    map
}

/// ADR 0091: split the strategy's flexible demand schedule into **priority
/// tranches** (senior-first) for the priority-aware flexible withdrawal. Returns
/// `out[p][m]` = goal-of-rank-`p`'s flexible USD demand at month `m`, in the
/// `goals` priority order (use
/// [`goal_plans_from_specs`](super::goal_plans_from_specs)), followed by a final
/// catch-all tranche for flexible flows bound to *no* goal — so the tranches sum
/// exactly to the aggregate `flexible_expenses_by_mfn` the strategy was built
/// with (`cashflow.sum_by_mfn(window, is_flex)`). `cashflow` + `window` must be
/// the SAME construction-time view + window the strategy used; `log` resolves
/// each goal's bound line names to the schedule's `source_event`s. Returns empty
/// when there are no goals (⇒ goal-blind, byte-identical).
pub fn planned_flex_demand_by_priority(
    cashflow: &cashflow::CashflowView<'_>,
    log: &events::EventLog,
    window: MfnWindow,
    goals: &[GoalPlan],
) -> Vec<Vec<f64>> {
    if goals.is_empty() {
        return Vec::new();
    }
    let line_events = line_name_to_event_ids_from_log(log);
    let mut claimed: HashSet<EventId> = HashSet::new();
    let mut out: Vec<Vec<f64>> = Vec::with_capacity(goals.len() + 1);
    for g in goals {
        let lines: Vec<&String> = match &g.rent_grade {
            Some(rent) => rent.cumulative_lines.iter().collect(),
            None => g.bindings.iter().flat_map(|b| b.lines.iter()).collect(),
        };
        let ids: HashSet<EventId> = lines
            .into_iter()
            .flat_map(|ln| line_events.get(ln).into_iter().flatten().copied())
            // A senior grade may already have bought these prerequisites.
            // Partition actual cash once even after priority reordering or
            // removal of a lower-grade goal (ADR 0132).
            .filter(|id| !claimed.contains(id))
            .collect();
        for id in &ids {
            claimed.insert(*id);
        }
        out.push(cashflow.sum_by_mfn(window, |f| f.is_flex() && ids.contains(&f.source_event)));
    }
    // Catch-all: flexible flows bound to no goal, so the tranches partition the
    // whole flexible schedule (the budget the frontier is measured against).
    out.push(cashflow.sum_by_mfn(window, |f| {
        f.is_flex() && !claimed.contains(&f.source_event)
    }));
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use cashflow::{CashflowEvent, CashflowState, CashflowView};
    use domain::currency::{Currency, USD};
    use domain::id::{MemberId, RecurringId};
    use domain::time::{Date, Timestamp};
    use events::{Actor, EventLog, SystemActor};
    use plan_loader::schema::{GoalBinding, GoalSpec, GoalUnitYaml, RentGradeYaml};
    use rust_decimal::Decimal;

    #[test]
    fn cumulative_rental_tranches_partition_native_cad_at_each_months_fx() {
        let start = Date::from_ymd(2026, 1, 1).unwrap();
        let ts = Timestamp::from_date(start);
        let mut log = EventLog::in_memory();
        let member = MemberId::new();
        for (name, amount) in [("lower", 1000), ("upper", 800), ("unbound", 200)] {
            log.append(cashflow::codec::encode(
                &CashflowEvent::RecurringExpenseStarted {
                    id: RecurringId::new(),
                    category: name.into(),
                    payer: member,
                    amount_per_period: Currency::<USD>::new(Decimal::from(amount)),
                    period: cashflow::event::Period::Monthly,
                    start,
                    end: Some(Date::from_ymd(2026, 12, 31).unwrap()),
                    condition: cashflow::Condition::Always,
                    facets: cashflow::facet::FacetBag {
                        category: cashflow::CategoryFacet::Discretionary,
                        currency: cashflow::CurrencyFacet::Cad,
                        path_dependence: cashflow::PathDependenceFacet::Independent,
                        tax: cashflow::TaxFacet::TaxFree,
                        social_insurance: cashflow::SocialInsuranceFacet::None,
                    },
                },
                EventId::new(),
                ts,
                ts,
                Actor::System(SystemActor::InitialPlanIngest),
            ))
            .unwrap();
        }
        let state = CashflowState::from_log(&log);
        let fx = BTreeMap::from([
            // FX levels are CAD per USD; the view takes reciprocals.
            (YearMonth::new(2026, 1).unwrap(), Decimal::from(2)),
            (YearMonth::new(2026, 2).unwrap(), Decimal::ONE),
        ]);
        let view = CashflowView::with_fx_per_month(&state, &fx, Decimal::ONE, ts);
        let specs: Vec<_> = ["lower", "upper"]
            .iter()
            .enumerate()
            .map(|(i, name)| GoalSpec {
                id: name.to_string(),
                priority: i as u32 + 1,
                jnd: 0.03,
                unit: GoalUnitYaml::FractionOfCostFunded,
                binds: vec![GoalBinding {
                    lines: vec![name.to_string()],
                    ..Default::default()
                }],
                rent_grade: Some(RentGradeYaml {
                    phase: "home".into(),
                    cumulative_lines: ["lower", "upper"][..=i]
                        .iter()
                        .map(|s| s.to_string())
                        .collect(),
                }),
                grade_own: None,
                group: None,
                label: None,
                description: None,
                natural_unit: None,
            })
            .collect();
        let goals = super::super::goal_plans_from_specs(&specs);
        let window = MfnWindow::from_origin(YearMonth::new(2026, 1).unwrap(), 2);
        let tranches = planned_flex_demand_by_priority(&view, &log, window, &goals);
        assert_eq!(
            tranches,
            vec![vec![500.0, 1000.0], vec![400.0, 800.0], vec![100.0, 200.0]]
        );
        let actual = view.sum_by_mfn(window, |f| f.is_flex());
        for m in 0..2 {
            assert_eq!(tranches.iter().map(|t| t[m]).sum::<f64>(), actual[m]);
        }
    }
}
