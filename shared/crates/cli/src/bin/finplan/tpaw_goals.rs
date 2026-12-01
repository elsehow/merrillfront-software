//! Goal reporting for the fast preview. Uses Merrillfront's existing monthly
//! priority waterfall and native yearly goal scorers, without another policy
//! run or event log per path.
use super::*;
use scoring::{GoalDemand, GoalUnit, PeriodFunding};
#[path = "tpaw_useful.rs"]
mod useful;
pub(super) use useful::{Difference, Histogram, Impact, difference, histograms, impact};

#[derive(Clone, Serialize, Deserialize)]
pub(super) struct GoalInput {
    pub id: String,
    pub label: String,
    pub priority: u32,
    pub unit: GoalUnit,
    pub target_description: String,
    pub unsupported: Option<String>,
    pub gift_tier: Option<String>,
    pub slices: Vec<(Option<u32>, Vec<f64>)>,
}

fn target_description(unit: &GoalUnit) -> String {
    match unit {
        GoalUnit::FractionOfPeriodsCovered { cover_threshold } => format!(
            "At least {:.0}% funded in every active year",
            cover_threshold * 100.0
        ),
        GoalUnit::FractionOfClaimantsCleared {
            clear_threshold, ..
        } => format!(
            "At least {:.0}% of the planned cost funded for every child",
            clear_threshold * 100.0
        ),
        GoalUnit::PNoSustainedBreach {
            short_threshold,
            sustained_periods,
        } => format!(
            "No {sustained_periods} consecutive years below {:.0}% funding",
            short_threshold * 100.0
        ),
        GoalUnit::FractionOfTimesFunded {
            fund_threshold,
            available,
        } => format!(
            "All {available} occasions at least {:.0}% funded",
            fund_threshold * 100.0
        ),
        GoalUnit::FractionOfCostFunded => "Full planned cost across its scheduled years".into(),
    }
}

/// A single family transfer, equally divided, in the youngest child's age-30
/// year. The input calendar has years, not birthdays; January is explicit in
/// the staged manifest. Other annual expenses keep their existing timing.
pub(super) fn consolidate_shared_gift(
    flexible: &mut [f64],
    by_line: &mut BTreeMap<String, Vec<f64>>,
    month: usize,
    children: usize,
) -> Result<()> {
    ensure!(
        children > 0 && month < flexible.len(),
        "invalid shared gift date or family size"
    );
    for tier in ["gift_base_premium", "gift_stretch_premium"] {
        let names: Vec<String> = (1..=children)
            .map(|child| format!("child{child}_{tier}"))
            .collect();
        ensure!(
            names.iter().all(|name| by_line.contains_key(name)),
            "shared gift is missing a child's {tier}"
        );
        let mut total = 0.0;
        for name in &names {
            let amounts = by_line.get_mut(name).unwrap();
            for (expense, amount) in flexible.iter_mut().zip(amounts) {
                total += *amount;
                *expense = (*expense - *amount).max(0.0);
                *amount = 0.0;
            }
        }
        for name in names {
            by_line.get_mut(&name).unwrap()[month] = total / children as f64;
        }
        flexible[month] += total;
    }
    Ok(())
}

pub(super) fn prepare_goals(
    specs: &[plan_loader::schema::GoalSpec],
    by_line: &BTreeMap<String, Vec<f64>>,
    months: usize,
) -> Result<Vec<GoalInput>> {
    let mut bound_lines = BTreeSet::new();
    scoring::goal_plans_from_specs(specs).into_iter().map(|goal| {
        let id = goal.goal.id.as_str();
        let gift_tier = match id {
            "child_gift_base" => Some("base".into()),
            "child_gift_stretch" => Some("stretch".into()),
            _ => None,
        };
        let unsupported = (goal.own_and_hold.is_some() || goal.grade_own.is_some() || goal.rent_grade.is_some())
            .then(|| "Ownership and housing-grade achievement require a state-based score; housing costs remain in the cashflow model.".into());
        let mut slices = Vec::new();
        if unsupported.is_none() {
            for binding in &goal.bindings {
                for line in &binding.lines {
                    ensure!(bound_lines.insert(line.clone()), "flexible cashflow {line} is bound to more than one goal claimant");
                }
                if gift_tier.is_some() {
                    // The source gift goal binds all children together. Split
                    // its cashflows by child before reducing path quantiles.
                    for line in &binding.lines {
                        let (child, _) = line.strip_prefix("child").and_then(|s| s.split_once('_')).context("gift line has no child identity")?;
                        let claimant = child.parse::<u32>()?.checked_sub(1).context("child indices start at 1")?;
                        slices.push((Some(claimant), by_line.get(line).cloned().unwrap_or_else(|| vec![0.0; months])));
                    }
                } else {
                    let mut demand = vec![0.0; months];
                    for line in &binding.lines {
                        if let Some(amounts) = by_line.get(line) {
                            for (d, amount) in demand.iter_mut().zip(amounts) { *d += amount; }
                        }
                    }
                    slices.push((binding.claimant, demand));
                }
            }
        }
        Ok(GoalInput {
            id: id.into(), label: goal.label.unwrap_or_else(|| id.replace('_', " ")),
            priority: goal.goal.priority, target_description: target_description(&goal.goal.unit),
            unit: goal.goal.unit, unsupported, gift_tier, slices,
        })
    }).collect()
}

pub(super) fn demands(goals: &[GoalInput]) -> Vec<GoalDemand> {
    goals
        .iter()
        .map(|g| GoalDemand {
            claimants: g.slices.clone(),
            rent_phase: None,
        })
        .collect()
}

pub(super) struct PathGoals {
    scores: Vec<f64>,
    gifts: Vec<f64>,
    funded_fractions: Vec<f64>,
    worst_annual_cuts: Vec<f64>,
    shortfall_years: Vec<f64>,
    useful: Vec<useful::PathOutcome>,
}

/// Assign an already-withdrawn budget. Unscored scheduled expenses keep their
/// funding before the named-goal waterfall; only dollars beyond ALL scheduled
/// flexible costs are extra. This never changes TPAW's withdrawals or wealth.
#[derive(Debug)]
pub(super) struct MonthlyBudget {
    pub named_pool: f64,
    pub unscored_funded: f64,
    pub flexible_funded: f64,
    pub extra: f64,
}

pub(super) fn monthly_budget(
    flexible_target: f64,
    named_target: f64,
    flexible_withdrawal: f64,
    general_withdrawal: f64,
) -> MonthlyBudget {
    let available = flexible_withdrawal + general_withdrawal;
    let unscored_funded = available.min((flexible_target - named_target).max(0.0));
    let named_pool = (available - unscored_funded).min(named_target);
    let flexible_funded = unscored_funded + named_pool;
    MonthlyBudget {
        named_pool,
        unscored_funded,
        flexible_funded,
        extra: (available - flexible_funded).max(0.0),
    }
}

pub(super) fn score_path(
    goals: &[GoalInput],
    demands: &[GoalDemand],
    pool: &[f64],
    years: &[i32],
    children: usize,
) -> PathGoals {
    let funding = scoring::goal_funding_details_from_monthly(pool, demands, years);
    let scores: Vec<f64> = goals
        .iter()
        .zip(&funding)
        .map(|(g, detail)| g.unit.score_path(&detail.periods))
        .collect();
    let mut gifts = vec![0.0; children];
    for (goal, detail) in goals.iter().zip(&funding) {
        if goal.gift_tier.is_some() {
            for PeriodFunding {
                claimant, funded, ..
            } in &detail.periods
            {
                if let Some(child) = claimant {
                    gifts[*child as usize] += funded;
                }
            }
        }
    }
    let mut funded_fractions = Vec::new();
    let mut worst_annual_cuts = Vec::new();
    let mut shortfall_years = Vec::new();
    for detail in &funding {
        funded_fractions.push(GoalUnit::FractionOfCostFunded.score_path(&detail.periods));
        // Periods retain claimant identity. Aggregate claimants within a year
        // for severity without changing the native per-child success score.
        let cuts: Vec<f64> = detail
            .years
            .iter()
            .filter(|p| p.planned > 0.0)
            .map(|p| (1.0 - p.funded / p.planned).clamp(0.0, 1.0))
            .collect();
        worst_annual_cuts.push(cuts.iter().copied().fold(0.0, f64::max));
        shortfall_years.push(cuts.iter().filter(|c| **c > 0.01 + 1e-9).count() as f64);
    }
    PathGoals {
        useful: goals
            .iter()
            .zip(&funding)
            .zip(&scores)
            .map(|((g, detail), score)| {
                let months = (0..years.len())
                    .filter(|m| g.slices.iter().any(|(_, d)| d[*m] > 0.0))
                    .count();
                useful::measure(g, detail, *score, months, children)
            })
            .collect(),
        scores,
        gifts,
        funded_fractions,
        worst_annual_cuts,
        shortfall_years,
    }
}

#[derive(Serialize)]
pub(super) struct GoalOutcome {
    id: String,
    label: String,
    priority: u32,
    target_description: String,
    status: &'static str,
    reason: Option<String>,
    probability_complete: Option<f64>,
    achievement: Option<Quantiles>,
    funded_fraction: Option<Quantiles>,
    expected_funded_fraction: Option<f64>,
    worst_annual_cut: Option<Quantiles>,
    years_with_cut_over_one_percent: Option<Quantiles>,
    planned_usd: f64,
    start_year: Option<i32>,
    end_year: Option<i32>,
    useful: Option<useful::Outcome>,
}

#[derive(Serialize)]
pub(super) struct GiftOutcome {
    child: usize,
    year: i32,
    base_target_usd: f64,
    total_target_usd: f64,
    amount_usd: Quantiles,
    probability_base: f64,
    probability_total: f64,
    expected_usd: f64,
    cost_vs_planned: Option<Difference>,
    histogram: Option<Histogram>,
}

fn meets(value: f64, target: f64) -> bool {
    value + target.abs().max(1.0) * 1e-6 >= target
}

pub(super) fn reduce(
    goals: &[GoalInput],
    paths: &[&PathGoals],
    years: &[i32],
    children: usize,
) -> (Vec<GoalOutcome>, Vec<GiftOutcome>) {
    let mut full_pool = vec![0.0; years.len()];
    for (_, amounts) in goals.iter().flat_map(|g| &g.slices) {
        for (pool, amount) in full_pool.iter_mut().zip(amounts) {
            *pool += amount;
        }
    }
    let full = score_path(goals, &demands(goals), &full_pool, years, children);
    let outcomes = goals
        .iter()
        .enumerate()
        .filter(|(_, g)| g.id != "one_tool_extra")
        .map(|(i, g)| {
            let planned: f64 = g.slices.iter().flat_map(|(_, d)| d).sum();
            let active_years: Vec<i32> = years
                .iter()
                .enumerate()
                .filter(|(m, _)| g.slices.iter().any(|(_, d)| d[*m] > 0.0))
                .map(|(_, y)| *y)
                .collect();
            let status = if g.unsupported.is_some() {
                "not_scored"
            } else if planned <= 0.0 {
                "not_applicable"
            } else {
                "scored"
            };
            GoalOutcome {
                useful: (status == "scored").then(|| {
                    useful::reduce(
                        g,
                        &paths.iter().map(|p| &p.useful[i]).collect::<Vec<_>>(),
                        full.useful[i].value,
                    )
                }),
                id: g.id.clone(),
                label: g.label.clone(),
                priority: g.priority,
                target_description: g.target_description.clone(),
                status,
                reason: g.unsupported.clone(),
                probability_complete: (status == "scored").then(|| {
                    paths.iter().filter(|p| meets(p.scores[i], 1.0)).count() as f64
                        / paths.len() as f64
                }),
                achievement: (status == "scored")
                    .then(|| quantiles(paths.iter().map(|p| p.scores[i]).collect())),
                funded_fraction: (status == "scored")
                    .then(|| quantiles(paths.iter().map(|p| p.funded_fractions[i]).collect())),
                expected_funded_fraction: (status == "scored").then(|| {
                    paths.iter().map(|p| p.funded_fractions[i]).sum::<f64>() / paths.len() as f64
                }),
                worst_annual_cut: (status == "scored")
                    .then(|| quantiles(paths.iter().map(|p| p.worst_annual_cuts[i]).collect())),
                years_with_cut_over_one_percent: (status == "scored")
                    .then(|| quantiles(paths.iter().map(|p| p.shortfall_years[i]).collect())),
                planned_usd: planned,
                start_year: active_years.first().copied(),
                end_year: active_years.last().copied(),
            }
        })
        .collect();
    let gifts = (0..children)
        .filter_map(|child| {
            let mut base = 0.0;
            let mut total = 0.0;
            let mut year = None;
            for g in goals.iter().filter(|g| g.gift_tier.is_some()) {
                for (_, d) in g.slices.iter().filter(|(c, _)| *c == Some(child as u32)) {
                    let amount: f64 = d.iter().sum();
                    total += amount;
                    if g.gift_tier.as_deref() == Some("base") {
                        base += amount;
                    }
                    if let Some(m) = d.iter().position(|v| *v > 0.0) {
                        year = Some(year.map_or(years[m], |y: i32| y.min(years[m])));
                    }
                }
            }
            year.map(|year| GiftOutcome {
                child: child + 1,
                year,
                base_target_usd: base,
                total_target_usd: total,
                // Sum each child's base + stretch on EACH path before quantiles.
                amount_usd: quantiles(paths.iter().map(|p| p.gifts[child]).collect()),
                expected_usd: paths.iter().map(|p| p.gifts[child]).sum::<f64>()
                    / paths.len() as f64,
                cost_vs_planned: None,
                histogram: None,
                probability_base: paths.iter().filter(|p| meets(p.gifts[child], base)).count()
                    as f64
                    / paths.len() as f64,
                probability_total: paths
                    .iter()
                    .filter(|p| meets(p.gifts[child], total))
                    .count() as f64
                    / paths.len() as f64,
            })
        })
        .collect();
    (outcomes, gifts)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn attach_differences(
    inputs: &[GoalInput],
    planned: &[&PathGoals],
    allowance: &[&PathGoals],
    outcomes: &mut [GoalOutcome],
    gifts: &mut [GiftOutcome],
    planned_outcomes: &mut [GoalOutcome],
    planned_gifts: &mut [GiftOutcome],
    fx: f64,
) {
    for outcome in outcomes {
        let i = inputs
            .iter()
            .position(|g| g.id == outcome.id)
            .expect("known goal");
        if let Some(useful) = &mut outcome.useful {
            let (left, right) = histograms(
                &planned
                    .iter()
                    .map(|p| p.useful[i].value)
                    .collect::<Vec<_>>(),
                &allowance
                    .iter()
                    .map(|p| p.useful[i].value)
                    .collect::<Vec<_>>(),
                useful.target,
                matches!(useful.kind, "children" | "years_per_child"),
            );
            planned_outcomes
                .iter_mut()
                .find(|g| g.id == outcome.id)
                .unwrap()
                .useful
                .as_mut()
                .unwrap()
                .histogram = Some(left);
            useful.histogram = Some(right);
            useful.comparison = Some(impact(
                &planned
                    .iter()
                    .map(|p| p.useful[i].value)
                    .collect::<Vec<_>>(),
                &allowance
                    .iter()
                    .map(|p| p.useful[i].value)
                    .collect::<Vec<_>>(),
                useful.kind,
                useful.target,
                fx,
            ));
            useful.cost_vs_planned = Some(difference(
                &planned
                    .iter()
                    .map(|p| p.useful[i].value)
                    .collect::<Vec<_>>(),
                &allowance
                    .iter()
                    .map(|p| p.useful[i].value)
                    .collect::<Vec<_>>(),
            ));
        }
    }
    for gift in gifts {
        let child = gift.child - 1;
        let (left, right) = histograms(
            &planned.iter().map(|p| p.gifts[child]).collect::<Vec<_>>(),
            &allowance.iter().map(|p| p.gifts[child]).collect::<Vec<_>>(),
            gift.total_target_usd,
            false,
        );
        planned_gifts
            .iter_mut()
            .find(|g| g.child == gift.child)
            .unwrap()
            .histogram = Some(left);
        gift.histogram = Some(right);
        gift.cost_vs_planned = Some(difference(
            &planned.iter().map(|p| p.gifts[child]).collect::<Vec<_>>(),
            &allowance.iter().map(|p| p.gifts[child]).collect::<Vec<_>>(),
        ));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn goal(id: &str, tier: Option<&str>, slices: Vec<(Option<u32>, Vec<f64>)>) -> GoalInput {
        GoalInput {
            id: id.into(),
            label: id.into(),
            priority: 1,
            unit: GoalUnit::FractionOfCostFunded,
            target_description: "Full planned cost".into(),
            unsupported: None,
            gift_tier: tier.map(str::to_string),
            slices,
        }
    }

    #[test]
    fn family_trips_weight_years_equally_and_do_not_count_children_as_trips() {
        for size in [1.0, 2.0] {
            let goals = vec![goal(
                "travel_domestic",
                None,
                vec![(None, vec![100.0 * size, 300.0 * size])],
            )];
            let p = score_path(
                &goals,
                &demands(&goals),
                &[50.0 * size, 300.0 * size],
                &[2030, 2031],
                3,
            );
            let (out, _) = reduce(&goals, &[&p], &[2030, 2031], 3);
            let useful = out[0].useful.as_ref().unwrap();
            assert_eq!(useful.expected, 1.5);
            assert_eq!(useful.target, 2.0);
        }
    }

    #[test]
    fn native_child_years_remain_per_child_and_travel_flags_persistent_gaps() {
        let mut care = goal(
            "early_childhood",
            None,
            vec![(Some(0), vec![100.0, 100.0]), (Some(1), vec![100.0, 100.0])],
        );
        care.unit = GoalUnit::FractionOfPeriodsCovered {
            cover_threshold: 0.99,
        };
        let goals = vec![care];
        let p = score_path(&goals, &demands(&goals), &[200.0, 0.0], &[2030, 2031], 2);
        let (out, _) = reduce(&goals, &[&p], &[2030, 2031], 2);
        assert_eq!(out[0].useful.as_ref().unwrap().expected, 1.0);
        assert_eq!(out[0].useful.as_ref().unwrap().target, 2.0);

        let travel = vec![goal(
            "travel_international",
            None,
            vec![(None, vec![100.0; 20])],
        )];
        let years: Vec<_> = (2030..2050).collect();
        let run = |missing: &[usize]| {
            let mut pool = vec![100.0; 20];
            for m in missing {
                pool[*m] = 0.0;
            }
            score_path(&travel, &demands(&travel), &pool, &years, 2)
        };
        let isolated = run(&[0, 5, 10]);
        let consecutive = run(&[0, 1, 2]);
        assert_eq!(isolated.useful[0].value, consecutive.useful[0].value);
        assert!(isolated.useful[0].acceptable);
        assert!(!consecutive.useful[0].acceptable);
    }

    #[test]
    fn shared_gift_is_one_equal_transfer_and_preserves_the_total_budget() {
        let mut by_line = BTreeMap::from([
            ("child1_gift_base_premium".into(), vec![50.0, 50.0, 0.0]),
            ("child2_gift_base_premium".into(), vec![0.0, 50.0, 50.0]),
            (
                "child1_gift_stretch_premium".into(),
                vec![200.0, 200.0, 0.0],
            ),
            (
                "child2_gift_stretch_premium".into(),
                vec![0.0, 200.0, 200.0],
            ),
        ]);
        let mut flexible = vec![260.0, 510.0, 260.0];
        consolidate_shared_gift(&mut flexible, &mut by_line, 2, 2).unwrap();
        assert_eq!(flexible, vec![10.0, 10.0, 1010.0]);
        assert_eq!(
            by_line["child1_gift_base_premium"],
            by_line["child2_gift_base_premium"]
        );
        assert_eq!(
            by_line["child1_gift_stretch_premium"],
            by_line["child2_gift_stretch_premium"]
        );
        let goals = vec![
            goal(
                "base",
                Some("base"),
                vec![
                    (Some(0), by_line["child1_gift_base_premium"].clone()),
                    (Some(1), by_line["child2_gift_base_premium"].clone()),
                ],
            ),
            goal(
                "stretch",
                Some("stretch"),
                vec![
                    (Some(0), by_line["child1_gift_stretch_premium"].clone()),
                    (Some(1), by_line["child2_gift_stretch_premium"].clone()),
                ],
            ),
        ];
        for pool in [0.0, 150.0, 500.0, 1000.0, 1500.0] {
            let p = score_path(
                &goals,
                &demands(&goals),
                &[0.0, 0.0, pool],
                &[2057, 2057, 2058],
                2,
            );
            assert_eq!(p.gifts, vec![pool.min(1000.0) / 2.0; 2]);
            let (_, out) = reduce(&goals, &[&p], &[2057, 2057, 2058], 2);
            assert_eq!(out[0].year, 2058);
            assert_eq!(out[1].year, 2058);
        }
    }

    #[test]
    fn general_spending_tops_up_goals_and_only_the_remainder_is_extra() {
        let goals = vec![goal("travel", None, vec![(None, vec![1000.0])])];
        let budget = monthly_budget(1000.0, 1000.0, 900.0, 300.0);
        let p = score_path(&goals, &demands(&goals), &[budget.named_pool], &[2030], 0);
        assert_eq!(p.scores, vec![1.0]);
        assert_eq!(budget.extra, 200.0);
        assert_eq!(budget.flexible_funded + budget.extra, 1200.0);
    }

    #[test]
    fn unscored_expenses_and_gifts_share_one_budget_in_priority_order() {
        let goals = vec![
            goal("lifestyle", None, vec![(None, vec![100.0])]),
            goal("gift", Some("base"), vec![(Some(0), vec![100.0])]),
        ];
        for (flex, general, gift, extra) in [(125.0, 50.0, 50.0, 0.0), (125.0, 150.0, 100.0, 50.0)]
        {
            let b = monthly_budget(225.0, 200.0, flex, general);
            let p = score_path(&goals, &demands(&goals), &[b.named_pool], &[2057], 1);
            assert_eq!(p.scores[0], 1.0);
            assert_eq!(p.gifts, vec![gift]);
            assert_eq!(b.unscored_funded, 25.0);
            assert_eq!(b.extra, extra);
            assert_eq!(100.0 + gift + b.unscored_funded + b.extra, flex + general);
        }
        let b = monthly_budget(225.0, 200.0, 10.0, 0.0);
        assert_eq!(b.named_pool, 0.0);
        assert_eq!(b.unscored_funded, 10.0);
        assert_eq!(b.extra, 0.0);
    }

    #[test]
    fn monthly_surplus_does_not_erase_other_months_cuts() {
        let goals = vec![goal("lifestyle", None, vec![(None, vec![100.0, 100.0])])];
        let first = monthly_budget(100.0, 100.0, 200.0, 100.0);
        let second = monthly_budget(100.0, 100.0, 50.0, 0.0);
        let p = score_path(
            &goals,
            &demands(&goals),
            &[first.named_pool, second.named_pool],
            &[2030, 2031],
            0,
        );
        assert_eq!(p.funded_fractions, vec![0.75]);
        assert_eq!(p.worst_annual_cuts, vec![0.5]);
        assert_eq!(p.shortfall_years, vec![1.0]);
        assert_eq!(first.extra, 200.0);
        let (out, _) = reduce(&goals, &[&p], &[2030, 2031], 0);
        assert_eq!(out[0].probability_complete, Some(0.0));
    }

    #[test]
    fn annual_cut_years_count_calendar_years_not_child_claimants() {
        let goals = vec![goal(
            "children",
            None,
            vec![(Some(0), vec![100.0, 100.0]), (Some(1), vec![100.0, 100.0])],
        )];
        let p = score_path(&goals, &demands(&goals), &[100.0, 200.0], &[2030, 2030], 2);
        assert_eq!(p.funded_fractions, vec![0.75]);
        assert_eq!(p.worst_annual_cuts, vec![0.25]);
        assert_eq!(p.shortfall_years, vec![1.0]);
    }

    #[test]
    fn gifts_only_receive_the_pool_left_after_senior_goals() {
        let goals = vec![
            goal("childcare", None, vec![(None, vec![100.0])]),
            goal("gift", Some("base"), vec![(Some(0), vec![100.0])]),
        ];
        let p = score_path(&goals, &demands(&goals), &[150.0], &[2057], 1);
        assert_eq!(p.scores, vec![1.0, 0.5]);
        assert_eq!(p.gifts, vec![50.0]);
        let (out, gifts) = reduce(&goals, &[&p], &[2057], 1);
        assert_eq!(out[0].probability_complete, Some(1.0));
        assert_eq!(out[1].probability_complete, Some(0.0));
        assert_eq!(gifts[0].amount_usd.p50, 50.0);
    }

    #[test]
    fn sums_gift_tiers_per_path_before_taking_quantiles() {
        let goals = vec![
            goal("base", Some("base"), vec![(Some(0), vec![100.0, 0.0])]),
            goal(
                "stretch",
                Some("stretch"),
                vec![(Some(0), vec![0.0, 100.0])],
            ),
        ];
        let d = demands(&goals);
        let a = score_path(&goals, &d, &[100.0, 0.0], &[2057, 2057], 1);
        let b = score_path(&goals, &d, &[0.0, 100.0], &[2057, 2057], 1);
        let (_, gifts) = reduce(&goals, &[&a, &b], &[2057, 2057], 1);
        assert_eq!(gifts[0].amount_usd.p10, 100.0);
        assert_eq!(gifts[0].amount_usd.p90, 100.0);
        assert_eq!(gifts[0].probability_base, 1.0);
        assert_eq!(gifts[0].probability_total, 0.0);
    }

    #[test]
    fn reports_children_at_their_own_gift_dates_without_averaging_them() {
        let goals = vec![goal(
            "base",
            Some("base"),
            vec![(Some(0), vec![100.0, 0.0]), (Some(1), vec![0.0, 100.0])],
        )];
        let p = score_path(&goals, &demands(&goals), &[100.0, 25.0], &[2057, 2058], 2);
        let (_, gifts) = reduce(&goals, &[&p], &[2057, 2058], 2);
        assert_eq!(gifts[0].year, 2057);
        assert_eq!(gifts[0].amount_usd.p50, 100.0);
        assert_eq!(gifts[1].year, 2058);
        assert_eq!(gifts[1].amount_usd.p50, 25.0);
    }

    #[test]
    fn honors_native_goal_thresholds_and_does_not_greenlight_unscored_goals() {
        let mut school = goal("school", None, vec![(None, vec![100.0, 100.0])]);
        school.unit = GoalUnit::FractionOfPeriodsCovered {
            cover_threshold: 0.95,
        };
        let mut home = goal("home", None, vec![]);
        home.unsupported = Some("state required".into());
        let goals = vec![school, home, goal("inactive", None, vec![])];
        let p = score_path(&goals, &demands(&goals), &[95.0, 95.0], &[2030, 2031], 0);
        let (out, _) = reduce(&goals, &[&p], &[2030, 2031], 0);
        assert_eq!(out[0].probability_complete, Some(1.0));
        assert_eq!(out[1].status, "not_scored");
        assert_eq!(out[1].probability_complete, None);
        assert_eq!(out[2].status, "not_applicable");
        assert_eq!(out[2].probability_complete, None);
    }
}
