//! Shared current-month cash accounting before returns. The tax authority can
//! preview this operation on a clone to source settlement from the balances
//! consumption actually leaves, including newly saved pay. No tax math here.
//!
//! Spending is paid as `shared/spec` pays a need (`Merrillfront/Simulator/Funding/Spec.lean`,
//! `fund_consumed`): the month's pay first, then the accounts the withdrawal
//! names, each giving all it holds or what it is asked. What they cannot pay,
//! and what the withdrawal names no account for, is never refused: the
//! household spends that much less this month, and the fold reports it
//! ([`PortfolioState::unpaid_spending_usd`]).
use super::{AccountFold, PortfolioState};
use crate::action::{AllocationDecision, WithdrawalDecision};
use domain::{
    currency::{Currency, USD},
    time::Timestamp,
};
use std::collections::BTreeMap;

pub fn fold(
    mut prior: PortfolioState,
    withdrawal: &WithdrawalDecision,
    allocation: &AllocationDecision,
    t: Timestamp,
    income: f64,
) -> PortfolioState {
    assert!(income.is_finite() && income >= 0.0, "invalid ledger income");
    let gross =
        (withdrawal.essential + withdrawal.flexible + withdrawal.discretionary).to_f64_lossy();
    // Consume this month's paycheck first, matching income_offset at the
    // realization seam. Gross debit then gross income can mint money when
    // individual account debit floors bind. Only the net crosses accounts.
    let net_draw = (gross - income).max(0.0);
    let net_income = (income - gross).max(0.0);
    let attribution = if gross == 0.0 {
        BTreeMap::new()
    } else {
        withdrawal
            .per_account_attribution
            .iter()
            .map(|(id, amount)| {
                (
                    *id,
                    Currency::<USD>::from_f64_retain(if gross > 0.0 {
                        amount.to_f64_lossy() * net_draw / gross
                    } else {
                        0.0
                    }),
                )
            })
            .collect()
    };
    // A recorded funded withdrawal must actually leave the accounts. In
    // particular, a product purchase cannot spend the same cash twice. An
    // account gives at most what it holds; what the accounts cannot give is
    // unpaid, and `fold_accounts` reports it.
    let mut unpaid = 0.0;
    for (id, amount) in &attribution {
        assert!(
            amount.to_f64_lossy() == 0.0 || prior.can_fund(id),
            "reserved account cannot fund consumption"
        );
        let available = prior
            .accounts()
            .find(|(key, _)| *key == id)
            .map(|(_, a)| a.balance_in_numeraire(prior.cad_to_usd()))
            .unwrap_or(0.0);
        unpaid += (amount.to_f64_lossy() - available.max(0.0)).max(0.0);
    }
    if attribution.is_empty() {
        unpaid = (net_draw - prior.spendable_balance()).max(0.0);
    } else {
        let named = attribution.values().map(|a| a.to_f64_lossy()).sum();
        unpaid += crate::unpaid_spending::unnamed(net_draw, named);
    }
    // A single account carries this aggregate verbatim: it falls by what was
    // paid, not by what was due.
    let aggregate_ending_balance = if unpaid > 0.0 {
        (prior.total_balance() - (net_draw - unpaid)).max(0.0)
    } else {
        (prior.total_balance() + income - gross).max(0.0)
    };
    // Apply consumption before returns, as in the shared withdrawal core.
    // Separating these two account operations keeps the single-account and
    // multi-account cashflow timing consistent, including a depleted earner.
    prior.fold_accounts(AccountFold {
        at: t.date(),
        aggregate_ending_balance,
        stock_fraction: allocation.stock_fraction,
        per_account_stock_fraction: &allocation.per_account,
        returns_a: 0.0,
        returns_b: 0.0,
        withdrawal_total: net_draw,
        attribution: &attribution,
        income: net_income,
    });
    prior
}

#[cfg(test)]
mod tests {}
