//! Pure rebalance/net-flow planning (ADR 0043 §4, §6). No I/O, no events —
//! returns the per-sleeve sell/buy turnover; the runner emits the realization.

#[derive(Debug, Clone, PartialEq, Default)]
pub struct RebalancePlan {
    pub equity_sell: f64,
    pub bond_sell: f64,
    pub bond_buy: f64,
    pub equity_buy: f64,
}

/// Given current sleeve values, a target equity fraction, the turn's net
/// withdrawal (>=0; contributions are negative), and a tolerance band,
/// compute the turnover. Withdrawals are funded from the over-weight sleeve
/// first (correctness: avoid sell-then-rebuy). Drift beyond `band` (as a
/// fraction of post-flow total) is realized to target.
pub fn plan_rebalance(
    equity: f64,
    bond: f64,
    target_sf: f64,
    withdrawal: f64,
    band: f64,
) -> RebalancePlan {
    let total = (equity + bond - withdrawal).max(0.0);
    let target_eq = target_sf * total;
    // Fund withdrawal from the sleeve currently over its target. Only the
    // post-funding equity value feeds the drift/turnover computation below, so
    // we track equity directly; the bond sleeve is implied (bond = total - eq
    // pre-rebalance) and never read on its own.
    let mut eq = equity;
    let mut remaining_bond = bond;
    if withdrawal > 0.0 {
        let over_equity = eq > target_eq;
        if over_equity {
            // Draw from equity first; spill the shortfall to bonds (bonds drop,
            // equity is unchanged by the spill).
            let from_equity = withdrawal.min(eq);
            eq -= from_equity;
            remaining_bond = (bond - (withdrawal - from_equity)).max(0.);
        } else {
            // Draw from bonds first; spill the shortfall to equity.
            let from_bond = withdrawal.min(bond);
            remaining_bond -= from_bond;
            let short = withdrawal - from_bond;
            eq -= short.min(eq);
        }
    }
    let drift = (eq - target_eq).abs();
    let mut plan = RebalancePlan::default();
    if total > 0.0 && drift > band * total {
        if eq > target_eq {
            plan.equity_sell = eq - target_eq;
            plan.bond_buy = plan.equity_sell;
        } else {
            plan.bond_sell = if withdrawal >= 0. {
                // At 100% stocks, (equity + bonds) - equity can exceed bonds
                // by one ULP. The actual post-flow source sleeve is the bound.
                (target_eq - eq).min(remaining_bond)
            } else {
                target_eq - eq
            };
            plan.equity_buy = plan.bond_sell;
        }
    }
    plan
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn full_equity_target_never_sells_more_bonds_than_exist() {
        let plan = plan_rebalance(1., 0.1, 1., 0., 0.);
        assert_eq!(plan.bond_sell, 0.1);
        assert_eq!(plan.equity_buy, 0.1);
        let with_withdrawal = plan_rebalance(1., 0.3, 1., 0.2, 0.);
        assert!(with_withdrawal.bond_sell <= 0.3 - 0.2);
    }

    #[test]
    fn de_risk_sells_equity_after_growth() {
        // account: equity 800, bond 200 (sf=0.8); target sf 0.5; withdrawal 100.
        // net-flow: fund the 100 withdrawal from the over-weight (equity) sleeve;
        // then realize residual drift to target on the equity sleeve.
        let plan = plan_rebalance(
            800.0, 200.0, 0.5, /*withdrawal*/ 100.0, /*band*/ 0.0,
        );
        // post-withdrawal total = 900; target equity = 450.
        // equity after funding withdrawal from equity = 800-100 = 700; sell 700-450=250 more.
        assert!((plan.equity_sell - 250.0).abs() < 1e-9);
        assert!((plan.bond_buy - 250.0).abs() < 1e-9);
    }
    #[test]
    fn within_band_no_realization() {
        let plan = plan_rebalance(520.0, 480.0, 0.5, 0.0, /*band*/ 0.05);
        assert_eq!(plan.equity_sell, 0.0);
        assert_eq!(plan.bond_sell, 0.0);
    }
    #[test]
    fn re_risk_buys_equity_when_under_target() {
        // equity 200, bond 800 (sf=0.2); target sf 0.5; no flow.
        // total=1000, target_eq=500; eq=200 under target -> sell bonds, buy equity 300.
        let plan = plan_rebalance(200.0, 800.0, 0.5, 0.0, /*band*/ 0.0);
        assert!((plan.bond_sell - 300.0).abs() < 1e-9);
        assert!((plan.equity_buy - 300.0).abs() < 1e-9);
        assert_eq!(plan.equity_sell, 0.0);
    }
    #[test]
    fn contribution_inflates_total_and_drifts_to_target() {
        // contribution = negative withdrawal of 100; equity 800, bond 200, target sf 0.8.
        // total = 800+200-(-100) = 1100; target_eq = 0.8*1100 = 880. The
        // `withdrawal > 0.0` funding branch is correctly skipped for a
        // contribution, so drift is measured on raw sleeves: eq=800 < 880, so
        // the helper sells bonds and buys equity 80 toward target. NOTE: the
        // pure helper folds the contribution into `total` rather than placing
        // the inflow into a sleeve; real contribution inflow placement is
        // exercised by Task 3.3 (runner wiring).
        let plan = plan_rebalance(
            800.0, 200.0, 0.8, /*withdrawal*/ -100.0, /*band*/ 0.0,
        );
        assert!((plan.bond_sell - 80.0).abs() < 1e-9);
        assert!((plan.equity_buy - 80.0).abs() < 1e-9);
        assert_eq!(plan.equity_sell, 0.0);
    }
}
