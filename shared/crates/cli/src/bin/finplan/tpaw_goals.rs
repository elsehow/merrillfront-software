//! The fast preview's goals: each goal's priority and dated demand, read from
//! the plan for the housing choice's reserve, and the split of a month's
//! flexible withdrawal into scheduled spending and extra. No goal is scored.
use super::*;
#[path = "tpaw_useful.rs"]
mod useful;
pub(super) use useful::{Difference, Histogram, Impact, difference, histograms, impact};

#[derive(Clone, Serialize, Deserialize)]
pub(super) struct GoalInput {
    pub id: String,
    pub label: String,
    pub priority: u32,
    pub unsupported: Option<String>,
    pub gift_tier: Option<String>,
    pub slices: Vec<(Option<u32>, Vec<f64>)>,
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
    plan_loader::schema::GoalSpec::in_priority_order(specs).into_iter().map(|goal| {
        let id = goal.id.as_str();
        let gift_tier = match id {
            "child_gift_base" => Some("base".into()),
            "child_gift_stretch" => Some("stretch".into()),
            _ => None,
        };
        // Housing grades and the ownership goal are housing choices, priced
        // by the housing policy; their costs stay in the cashflow model and
        // reserve nothing here. A grade carries its cumulative rental lines;
        // the ownership goal binds none.
        let unsupported = (goal.rent_grade.is_some() || goal.binds.is_empty())
            .then(|| "Housing grades and ownership are housing choices; their costs remain in the cashflow model.".into());
        let mut slices = Vec::new();
        if unsupported.is_none() {
            for binding in &goal.binds {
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
            id: id.into(), label: goal.label.clone().unwrap_or_else(|| id.replace('_', " ")),
            priority: goal.priority, unsupported, gift_tier, slices,
        })
    }).collect()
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

#[cfg(test)]
mod tests {
    use super::*;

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
    }

    #[test]
    fn general_spending_tops_up_goals_and_only_the_remainder_is_extra() {
        let budget = monthly_budget(1000.0, 1000.0, 900.0, 300.0);
        assert_eq!(budget.named_pool, 1000.0);
        assert_eq!(budget.extra, 200.0);
        assert_eq!(budget.flexible_funded + budget.extra, 1200.0);
    }

    #[test]
    fn unscored_expenses_and_gifts_share_one_budget_in_priority_order() {
        for (flex, general, gift, extra) in [(125.0, 50.0, 50.0, 0.0), (125.0, 150.0, 100.0, 50.0)]
        {
            let b = monthly_budget(225.0, 200.0, flex, general);
            assert_eq!(b.named_pool, 100.0 + gift);
            assert_eq!(b.unscored_funded, 25.0);
            assert_eq!(b.extra, extra);
            assert_eq!(100.0 + gift + b.unscored_funded + b.extra, flex + general);
        }
        let b = monthly_budget(225.0, 200.0, 10.0, 0.0);
        assert_eq!(b.named_pool, 0.0);
        assert_eq!(b.unscored_funded, 10.0);
        assert_eq!(b.extra, 0.0);
    }
}
