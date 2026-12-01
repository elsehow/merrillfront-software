//! Drain primitives, withdrawal ceiling/floor, allocation application.
//!
//! Strategy-agnostic. Consumed by every concrete withdrawal strategy
//! (TPAW today; SPAW in Phase 1d.10).
//!
//! Verbatim port from upstream `~/Projects/tpaw/src/lib/simulate/run/run_common.rs`
//! with our vocabulary mapping applied:
//!
//! | Upstream TPAW         | Ours          |
//! |-----------------------|---------------|
//! | `target.essential`    | `target.essential` |
//! | `target.discretionary`| `target.flexible`  |
//! | `target.general`      | `target.discretionary` |
//!
//! Drain order is preserved: essential → flexible → discretionary
//! (upstream: essential → discretionary → general).
//!
//! The renamed fields propagate through `WithdrawalResult` and the
//! per-bucket arguments to `apply_withdrawal_ceiling_and_floor`.
//!
//! Upstream provenance + SHA pin: see [`SYNC.md`](SYNC.md) (Phase 1d.9
//! relocated this file from `tpaw/run_common.rs`; SHA inherited).

/// Stateful drain-with-clamp account. Mirrors `AccountForWithdrawal` in
/// upstream tpaw. Used by the precomputation phase to constrain
/// NPV-based spending budgets to available wealth in
/// essential → flexible → legacy → discretionary order.
#[derive(Clone, Copy, Debug)]
pub struct AccountForWithdrawal {
    pub balance: f64,
}

impl AccountForWithdrawal {
    #[inline]
    pub fn new(balance: f64) -> Self {
        Self { balance }
    }

    /// Returns the actual amount withdrawn (clamped to remaining balance).
    #[inline]
    pub fn withdraw(&mut self, amount: f64) -> f64 {
        if self.balance < amount {
            let w = self.balance;
            self.balance = 0.0;
            w
        } else {
            self.balance -= amount;
            amount
        }
    }
}

/// Three withdrawal targets, drained in essential → flexible →
/// discretionary order.
///
/// Naming is ours; mapping to upstream TPAW: `flexible` =
/// `discretionary` (upstream), `discretionary` = `general` (upstream).
#[derive(Clone, Copy, Debug)]
pub struct TargetWithdrawals {
    pub essential: f64,
    pub flexible: f64,
    pub discretionary: f64,
}

/// Apply ceiling/floor to the **discretionary** bucket of `target`. Returns a
/// `TargetWithdrawals` with `discretionary` clamped to
/// `[discretionary_spending_floor, discretionary_spending_ceiling]`.
///
/// **Side effect**: setting either bound to `Some(...)` also pins the
/// **flexible** bucket to the plan's per-month `curr_month_flexible_expense`
/// (no wealth-scaling). This is upstream's design — when the user expresses
/// a desired total-spending bound, flex stops scaling with wealth. `essential`
/// is never affected by this function — it's passed through unchanged.
///
/// `discretionary_spending_floor` applies only when `withdrawal_started`
/// (post-retirement). Our `discretionary` bucket = upstream `general`.
#[inline]
pub fn apply_withdrawal_ceiling_and_floor(
    target: TargetWithdrawals,
    curr_month_flexible_expense: f64,
    discretionary_spending_ceiling: Option<f64>,
    discretionary_spending_floor: Option<f64>,
    withdrawal_started: bool,
) -> TargetWithdrawals {
    let mut flexible = target.flexible;
    let mut discretionary = target.discretionary;

    if let Some(ceiling) = discretionary_spending_ceiling {
        flexible = flexible.min(curr_month_flexible_expense);
        discretionary = discretionary.min(ceiling);
    }
    if let Some(floor) = discretionary_spending_floor {
        flexible = flexible.max(curr_month_flexible_expense);
        if withdrawal_started {
            discretionary = discretionary.max(floor);
        }
    }
    TargetWithdrawals {
        essential: target.essential,
        flexible,
        discretionary,
    }
}

#[derive(Clone, Copy, Debug)]
pub struct WithdrawalResult {
    pub essential: f64,
    pub flexible: f64,
    pub discretionary: f64,
    pub total: f64,
    pub from_savings_portfolio_rate: f32,
}

#[derive(Clone, Copy, Debug)]
pub struct AfterContribWithdrawals {
    pub contributions: f64,
    pub withdrawals: WithdrawalResult,
    pub balance: f64,
    pub insufficient_funds: bool,
}

/// Drain helper matching upstream tpaw's per-call shortfall semantics:
/// `insufficient_funds` fires if any single withdraw runs short by more
/// than $1 (avoids float-noise false positives).
#[inline]
fn drain_with_flag(balance: &mut f64, amount: f64, insufficient: &mut bool) -> f64 {
    if *balance < amount {
        if amount - *balance > 1.0 {
            *insufficient = true;
        }
        let w = *balance;
        *balance = 0.0;
        w
    } else {
        *balance -= amount;
        amount
    }
}

#[inline]
pub fn apply_contributions_and_withdrawals(
    balance_starting: f64,
    contributions: f64,
    target: TargetWithdrawals,
) -> AfterContribWithdrawals {
    let mut balance = (balance_starting + contributions).max(0.0);
    let mut insufficient_funds = false;
    // Drain order: essential → flexible → discretionary (matches upstream
    // essential → discretionary → general with our renames).
    let w_essential = drain_with_flag(&mut balance, target.essential, &mut insufficient_funds);
    let w_flexible = drain_with_flag(&mut balance, target.flexible, &mut insufficient_funds);
    let w_discretionary =
        drain_with_flag(&mut balance, target.discretionary, &mut insufficient_funds);
    let w_total = w_essential + w_flexible + w_discretionary;

    let from_contributions = w_total.min(contributions);
    let from_savings = w_total - from_contributions;
    let rate = (from_savings / balance_starting) as f32;

    AfterContribWithdrawals {
        contributions,
        withdrawals: WithdrawalResult {
            essential: w_essential,
            flexible: w_flexible,
            discretionary: w_discretionary,
            total: w_total,
            from_savings_portfolio_rate: rate,
        },
        balance,
        insufficient_funds,
    }
}

#[derive(Clone, Copy, Debug)]
pub struct AllocationResult {
    pub stock_allocation_percent: f32,
    pub balance: f64,
    pub stock_allocation_on_total_portfolio: f32,
}

#[inline]
pub fn apply_allocation(
    stock_allocation_pct: f32,
    stock_return: f32,
    bond_return: f32,
    balance: f64,
    npv_income_without_current_month: f64,
) -> AllocationResult {
    let stocks = balance * stock_allocation_pct as f64;
    let bonds = balance - stocks;
    let new_balance = stocks * (1.0 + stock_return as f64) + bonds * (1.0 + bond_return as f64);
    let total_wealth = balance + npv_income_without_current_month;
    let alloc_on_total = if total_wealth > 0.0 {
        (stocks / total_wealth) as f32
    } else {
        0.0
    };
    AllocationResult {
        stock_allocation_percent: stock_allocation_pct,
        balance: new_balance,
        stock_allocation_on_total_portfolio: alloc_on_total,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // ---- Ported unit tests from upstream run_common.rs::tests
    //      (with field renames applied) ----

    #[test]
    fn ceiling_floor_none() {
        let result = apply_withdrawal_ceiling_and_floor(
            TargetWithdrawals {
                essential: 1000.0,
                flexible: 2000.0,
                discretionary: 3000.0,
            },
            500.0,
            None,
            None,
            true,
        );
        assert_eq!(result.essential, 1000.0);
        assert_eq!(result.flexible, 2000.0);
        assert_eq!(result.discretionary, 3000.0);
    }

    #[test]
    fn ceiling_binds() {
        let result = apply_withdrawal_ceiling_and_floor(
            TargetWithdrawals {
                essential: 1000.0,
                flexible: 2000.0,
                discretionary: 3000.0,
            },
            500.0,
            Some(600.0),
            None,
            true,
        );
        assert_eq!(result.flexible, 500.0); // capped to curr_month_flexible
        assert_eq!(result.discretionary, 600.0); // capped to ceiling
    }

    #[test]
    fn floor_binds_during_withdrawal() {
        let result = apply_withdrawal_ceiling_and_floor(
            TargetWithdrawals {
                essential: 1000.0,
                flexible: 2000.0,
                discretionary: 2500.0,
            },
            500.0,
            None,
            Some(3010.0),
            true,
        );
        assert_eq!(result.discretionary, 3010.0); // raised to floor
    }

    #[test]
    fn floor_no_effect_before_withdrawal() {
        let result = apply_withdrawal_ceiling_and_floor(
            TargetWithdrawals {
                essential: 1000.0,
                flexible: 2000.0,
                discretionary: 2500.0,
            },
            500.0,
            None,
            Some(3010.0),
            false,
        );
        assert_eq!(result.discretionary, 2500.0); // floor ignored pre-retirement
    }

    #[test]
    fn insufficient_funds_partial_withdrawal() {
        let result = apply_contributions_and_withdrawals(
            500.0,
            0.0,
            TargetWithdrawals {
                essential: 300.0,
                flexible: 400.0,
                discretionary: 300.0,
            },
        );
        assert!(result.insufficient_funds);
        assert_eq!(result.balance, 0.0);
        assert!(result.withdrawals.total <= 500.0);
    }

    #[test]
    fn apply_allocation_math() {
        // balance=10000, 50% stocks, stocks return 10%, bonds return 2%
        // stocks: 5000 * 1.10 = 5500; bonds: 5000 * 1.02 = 5100; total = 10600
        let result = apply_allocation(0.5_f32, 0.10_f32, 0.02_f32, 10000.0, 0.0);
        assert!(
            (result.balance - 10600.0).abs() < 0.01,
            "got {}",
            result.balance
        );
    }

    // ---- Property tests ----

    use proptest::prelude::*;

    proptest! {
        // Balance after drain is always non-negative; total withdrawn is
        // always ≤ (balance_starting + contributions).
        #[test]
        fn balance_non_negative_after_drain(
            balance in 0.0_f64..1_000_000.0,
            contribs in 0.0_f64..100_000.0,
            t_essential in 0.0_f64..50_000.0,
            t_flexible in 0.0_f64..50_000.0,
            t_discretionary in 0.0_f64..50_000.0,
        ) {
            let result = apply_contributions_and_withdrawals(
                balance,
                contribs,
                TargetWithdrawals {
                    essential: t_essential,
                    flexible: t_flexible,
                    discretionary: t_discretionary,
                },
            );
            prop_assert!(result.balance >= 0.0);
            prop_assert!(result.withdrawals.total <= balance + contribs + 1e-6);
            prop_assert_eq!(
                result.withdrawals.total,
                result.withdrawals.essential
                    + result.withdrawals.flexible
                    + result.withdrawals.discretionary
            );
        }

        // `insufficient_funds` flag is set whenever the total target
        // exceeds balance by more than $1 (the per-call threshold).
        #[test]
        fn insufficient_funds_flag_accurate(
            balance in 0.0_f64..10_000.0,
            t_essential in 0.0_f64..50_000.0,
            t_flexible in 0.0_f64..50_000.0,
            t_discretionary in 0.0_f64..50_000.0,
        ) {
            let result = apply_contributions_and_withdrawals(
                balance,
                0.0,
                TargetWithdrawals {
                    essential: t_essential,
                    flexible: t_flexible,
                    discretionary: t_discretionary,
                },
            );
            let total_target = t_essential + t_flexible + t_discretionary;
            let expected_insufficient = total_target > balance + 1.0;
            // Flag may also be true for smaller shortages drained across
            // multiple buckets; assert the implication, not equality.
            if expected_insufficient {
                prop_assert!(
                    result.insufficient_funds || result.withdrawals.total + 1.0 >= total_target
                );
            }
        }

        // `apply_allocation` preserves total wealth modulo returns.
        // stocks_after + bonds_after == balance * (1 + alloc*sr + (1-alloc)*br)
        // up to f64 precision.
        #[test]
        fn apply_allocation_preserves_proportional_returns(
            alloc in 0.0_f32..1.0_f32,
            sr in -0.20_f32..0.30_f32,
            br in -0.05_f32..0.10_f32,
            balance in 1.0_f64..1_000_000.0,
        ) {
            let result = apply_allocation(alloc, sr, br, balance, 0.0);
            let expected_balance = balance
                * (1.0_f64 + alloc as f64 * sr as f64 + (1.0 - alloc as f64) * br as f64);
            let rel_diff = (result.balance - expected_balance).abs() / expected_balance.abs().max(1.0);
            prop_assert!(
                rel_diff < 1e-10,
                "balance {} vs expected {} (rel diff {})",
                result.balance, expected_balance, rel_diff
            );
        }

        // ---- 1d.10 Task 6: primitive proptests deferred from 1d.9 ----

        /// `apply_allocation` returns `stock_allocation_percent` in [0, 1]
        /// whenever the input `stock_allocation_pct` is in [0, 1]. The
        /// field passes the input through; this pins that contract.
        #[test]
        fn apply_allocation_stock_fraction_in_unit_interval(
            stock_allocation in 0.0_f32..=1.0_f32,
            returns_stocks in -0.5_f32..0.5_f32,
            returns_bonds in -0.5_f32..0.5_f32,
            balance in 0.0_f64..1e9_f64,
            npv_income in 0.0_f64..1e9_f64,
        ) {
            let out = apply_allocation(
                stock_allocation, returns_stocks, returns_bonds, balance, npv_income,
            );
            prop_assert!(
                out.stock_allocation_percent >= 0.0 && out.stock_allocation_percent <= 1.0,
                "stock_allocation_percent {} out of [0,1]", out.stock_allocation_percent
            );
        }

        /// `apply_withdrawal_ceiling_and_floor` with `discretionary_spending_ceiling =
        /// Some(c)` caps `bounded.discretionary` to ≤ c (the upstream
        /// behavior: the ceiling clamps the discretionary bucket only;
        /// flexible is independently clamped to `curr_month_flexible`).
        #[test]
        fn apply_withdrawal_ceiling_caps_discretionary(
            essential in 0.0_f64..1e6_f64,
            flexible in 0.0_f64..1e6_f64,
            discretionary in 0.0_f64..1e6_f64,
            curr_month_flexible in 0.0_f64..1e6_f64,
            ceiling in 0.0_f64..1e6_f64,
        ) {
            let target = TargetWithdrawals { essential, flexible, discretionary };
            let bounded = apply_withdrawal_ceiling_and_floor(
                target, curr_month_flexible, Some(ceiling), None, true,
            );
            prop_assert!(
                bounded.discretionary <= ceiling + 1e-9,
                "discretionary {} exceeds ceiling {}",
                bounded.discretionary, ceiling,
            );
            prop_assert!(
                bounded.flexible <= curr_month_flexible + 1e-9,
                "flexible {} exceeds curr_month_flexible {}",
                bounded.flexible, curr_month_flexible,
            );
        }

        /// `apply_withdrawal_ceiling_and_floor` with `discretionary_spending_floor =
        /// Some(f)` and `withdrawal_started = true` lifts
        /// `bounded.discretionary` to ≥ f. Pre-retirement the floor is
        /// skipped for discretionary (upstream behavior).
        #[test]
        fn apply_withdrawal_floor_lifts_discretionary_post_retirement(
            essential in 0.0_f64..1e6_f64,
            flexible in 0.0_f64..1e6_f64,
            discretionary in 0.0_f64..1e6_f64,
            curr_month_flexible in 0.0_f64..1e6_f64,
            floor in 0.0_f64..1e6_f64,
        ) {
            let target = TargetWithdrawals { essential, flexible, discretionary };
            let bounded = apply_withdrawal_ceiling_and_floor(
                target, curr_month_flexible, None, Some(floor), true,
            );
            prop_assert!(
                bounded.discretionary >= floor - 1e-9,
                "discretionary {} below floor {}",
                bounded.discretionary, floor,
            );
            prop_assert!(
                bounded.flexible >= curr_month_flexible - 1e-9,
                "flexible {} below curr_month_flexible {}",
                bounded.flexible, curr_month_flexible,
            );
        }

        /// `apply_contributions_and_withdrawals`: the `WithdrawalResult.total`
        /// field must equal `essential + flexible + discretionary` for any
        /// `(balance, contributions, target)` input. Pins the invariant
        /// against future drift in the drain pipeline; today it's true by
        /// construction (`common.rs:147`).
        #[test]
        fn apply_contributions_and_withdrawals_total_equals_sum(
            balance in 0.0_f64..1e9_f64,
            contributions in 0.0_f64..1e6_f64,
            essential in 0.0_f64..1e6_f64,
            flexible in 0.0_f64..1e6_f64,
            discretionary in 0.0_f64..1e6_f64,
        ) {
            let target = TargetWithdrawals { essential, flexible, discretionary };
            let out = apply_contributions_and_withdrawals(balance, contributions, target);
            let sum = out.withdrawals.essential
                + out.withdrawals.flexible
                + out.withdrawals.discretionary;
            prop_assert!(
                (out.withdrawals.total - sum).abs() < 1e-9,
                "total {} != essential+flexible+discretionary {}",
                out.withdrawals.total, sum,
            );
        }
    }
}
