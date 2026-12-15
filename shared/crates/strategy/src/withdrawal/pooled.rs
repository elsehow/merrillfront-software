//! Monthly simulation of one pooled balance with prioritized payouts and returns.

use super::common::{
    AfterContribWithdrawals, TargetWithdrawals, WithdrawalResult, apply_allocation,
    apply_contributions_and_withdrawals,
};
use sim::runner::monthly;
use std::ops::{ControlFlow, Range};

/// A spending and allocation choice, with context for the observer.
pub struct Decision<R> {
    pub income: f64,
    pub withdrawals: TargetWithdrawals,
    pub stock: f32,
    pub record: R,
}

pub struct Receipt {
    pub withdrawals: WithdrawalResult,
    pub stock: f32,
    /// The pooled balance available to invest after income and withdrawals.
    pub invested: f64,
    pub ending: f64,
}

/// Advance a pooled balance, passing each receipt to the observer after growth.
/// The policy chooses from the opening balance before the market callback is
/// called. The callback supplies the real stock and bond returns applied to the
/// investment, including any modeled drag. This path has no account ledger.
pub fn run<S, R, E>(
    balance: &mut f64,
    state: &mut S,
    months: Range<usize>,
    mut decide: impl FnMut(&mut S, f64, usize) -> Result<Decision<R>, E>,
    mut market: impl FnMut(&mut S, usize) -> [f32; 2],
    mut observe: impl FnMut(&mut S, usize, Receipt, R) -> Result<ControlFlow<()>, E>,
) -> Result<usize, E> {
    monthly::advance(months, |month| {
        monthly::step_turn(PooledTurn {
            month,
            balance,
            state,
            decide: &mut decide,
            market: &mut market,
            observe: &mut observe,
        })
    })
}

struct PooledTurn<'a, S, D, M, O> {
    month: usize,
    balance: &'a mut f64,
    state: &'a mut S,
    decide: &'a mut D,
    market: &'a mut M,
    observe: &'a mut O,
}

impl<S, R, E, D, M, O> monthly::Turn for PooledTurn<'_, S, D, M, O>
where
    D: FnMut(&mut S, f64, usize) -> Result<Decision<R>, E>,
    M: FnMut(&mut S, usize) -> [f32; 2],
    O: FnMut(&mut S, usize, Receipt, R) -> Result<ControlFlow<()>, E>,
{
    type Decision = Decision<R>;
    type Draw = (AfterContribWithdrawals, [f32; 2]);
    type Settlement = (Receipt, R);
    type Error = E;

    fn decide(&mut self) -> Result<Self::Decision, E> {
        (self.decide)(self.state, *self.balance, self.month)
    }

    fn trade(&mut self, _: &Self::Decision) -> Result<(), E> {
        Ok(())
    }

    fn draw(&mut self, decision: &Self::Decision) -> Result<Self::Draw, E> {
        let flow = apply_contributions_and_withdrawals(
            *self.balance,
            decision.income,
            decision.withdrawals,
        );
        Ok((flow, (self.market)(self.state, self.month)))
    }

    fn settle(
        &mut self,
        decision: Self::Decision,
        draw: Self::Draw,
    ) -> Result<Self::Settlement, E> {
        let (flow, [stock, bond]) = draw;
        let allocation = apply_allocation(decision.stock, stock, bond, flow.balance, 0.);
        let receipt = Receipt {
            withdrawals: flow.withdrawals,
            stock: allocation.stock_allocation_percent,
            invested: flow.balance,
            ending: allocation.balance,
        };
        Ok((receipt, decision.record))
    }

    fn close(&mut self, (receipt, record): Self::Settlement) -> Result<ControlFlow<()>, E> {
        let ending = receipt.ending;
        let stop = (self.observe)(self.state, self.month, receipt, record)?;
        *self.balance = ending;
        Ok(stop)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pays_in_priority_order_before_growth_and_stops_after_reporting() {
        let mut balance = 8.;
        let mut phases = Vec::new();
        let completed = run(
            &mut balance,
            &mut phases,
            5..9,
            |phases, opening, month| {
                phases.push((month, "decision"));
                assert_eq!(opening, if month == 5 { 8. } else { 0. });
                let [income, essential, flexible, discretionary] = if month == 5 {
                    [2., 9., 3., 1.]
                } else {
                    [16., 8., 2., 2.]
                };
                Ok(Decision {
                    income,
                    withdrawals: TargetWithdrawals {
                        essential,
                        flexible,
                        discretionary,
                    },
                    stock: 0.25,
                    record: month,
                })
            },
            |phases, month| {
                phases.push((month, "market"));
                [0.5, -0.25]
            },
            |phases, month, receipt, decision_month| -> Result<_, ()> {
                phases.push((month, "receipt"));
                assert_eq!(month, decision_month);
                let w = receipt.withdrawals;
                let actual = [
                    w.essential,
                    w.flexible,
                    w.discretionary,
                    receipt.invested,
                    receipt.ending,
                ];
                if month == 5 {
                    assert_eq!(actual, [9., 1., 0., 0., 0.]);
                    Ok(ControlFlow::Continue(()))
                } else {
                    assert_eq!(actual, [8., 2., 2., 4., 3.75]);
                    Ok(ControlFlow::Break(()))
                }
            },
        );
        assert_eq!(completed, Ok(2));
        assert_eq!(balance, 3.75);
        assert_eq!(
            phases,
            [
                (5, "decision"),
                (5, "market"),
                (5, "receipt"),
                (6, "decision"),
                (6, "market"),
                (6, "receipt"),
            ]
        );
    }
}
