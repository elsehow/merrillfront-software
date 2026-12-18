//! The split of a month's flexible withdrawal into scheduled spending and extra.

/// Assign an already-withdrawn budget. Unscored scheduled expenses keep their
/// funding before the named-goal waterfall; only dollars beyond ALL scheduled
/// flexible costs are extra. This never changes TPAW's withdrawals or wealth.
#[derive(Debug)]
pub(super) struct MonthlyBudget {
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
        flexible_funded,
        extra: (available - flexible_funded).max(0.0),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn general_spending_tops_up_goals_and_only_the_remainder_is_extra() {
        let budget = monthly_budget(1000.0, 1000.0, 900.0, 300.0);
        assert_eq!(budget.flexible_funded, 1000.0);
        assert_eq!(budget.extra, 200.0);
        assert_eq!(budget.flexible_funded + budget.extra, 1200.0);
    }

    #[test]
    fn unscored_expenses_and_gifts_share_one_budget_in_priority_order() {
        for (flex, general, gift, extra) in [(125.0, 50.0, 50.0, 0.0), (125.0, 150.0, 100.0, 50.0)]
        {
            let b = monthly_budget(225.0, 200.0, flex, general);
            assert_eq!(b.flexible_funded, 125.0 + gift);
            assert_eq!(b.extra, extra);
            assert_eq!(b.flexible_funded + b.extra, flex + general);
        }
        let b = monthly_budget(225.0, 200.0, 10.0, 0.0);
        assert_eq!(b.flexible_funded, 10.0);
        assert_eq!(b.extra, 0.0);
    }
}
