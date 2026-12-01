//! Shared current-month cash accounting before returns. The tax authority can
//! preview this operation on a clone to source settlement from the balances
//! consumption actually leaves, including newly saved pay. No tax math here.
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
    assert!(
        net_draw <= prior.spendable_balance() + 0.01,
        "consumption exceeds eligible funding"
    );
    // A recorded funded withdrawal must actually leave the accounts. In
    // particular, a product purchase cannot spend the same cash twice.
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
        assert!(
            amount.to_f64_lossy() <= available + 0.01,
            "consumption attribution exceeds available funds; reserve capital trades before sequencing"
        );
    }
    // Apply consumption before returns, as in the shared withdrawal core.
    // Separating these two account operations keeps the single-account and
    // multi-account cashflow timing consistent, including a depleted earner.
    prior.fold_accounts(AccountFold {
        at: t.date(),
        aggregate_ending_balance: (prior.total_balance() + income - gross).max(0.0),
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
