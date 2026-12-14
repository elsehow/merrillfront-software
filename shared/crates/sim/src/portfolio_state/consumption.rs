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

impl PortfolioState {
    /// What this turn's spending left unpaid, in USD: the part of the draw
    /// left after the month's pay that the accounts asked to pay it could not
    /// give, because they held too little. Zero when the spending was paid.
    /// Whole cents: less than half a cent is nothing (`crate::unpaid_spending`).
    /// The runner logs it after the fold, and scoring reads the month's
    /// withdrawal less this amount (`SimView::collect_withdrawals_by_month`).
    pub fn unpaid_spending_usd(&self) -> f64 {
        self.unpaid_spending
    }
}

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
mod tests {
    use super::*;
    use crate::portfolio_state::{RuntimeAccount, funding::FundingPolicy};
    use domain::AccountType;
    use domain::id::AccountId;

    fn book(policy: FundingPolicy, accounts: &[(AccountId, AccountType, f64)]) -> PortfolioState {
        let mut state = PortfolioState::default();
        for (id, kind, cash) in accounts {
            state
                .accounts
                .insert(*id, RuntimeAccount::from_scalar(*cash, 0., *kind));
        }
        state.recompute_aggregate_cache();
        state.set_funding_policy(policy);
        state
    }

    fn usd(amount: f64) -> Currency<USD> {
        Currency::from_f64_retain(amount)
    }

    fn spend(state: &PortfolioState, due: f64, pay: f64) -> PortfolioState {
        let attribution = crate::account_routing::proportional_by_balance(state, usd(due));
        let withdrawal =
            WithdrawalDecision::new(usd(due), Currency::zero(), Currency::zero(), attribution)
                .with_income_offset(usd(pay));
        let allocation = AllocationDecision {
            stock_fraction: 0.,
            per_account: BTreeMap::new(),
        };
        let t = Timestamp::from_date(domain::time::Date::from_ymd(2026, 1, 1).unwrap());
        let mut state = state.clone();
        state.begin_consumption_fold(&[]);
        fold(state, &withdrawal, &allocation, t, pay)
    }

    #[test]
    fn spending_the_accounts_cannot_pay_is_reported_not_refused() {
        // $3,000 due, $500 of pay, and two accounts of $1,000: the pay and
        // the accounts give all they have, and $500 is unpaid.
        let cash = AccountId::new();
        let taxable = AccountId::new();
        let state = book(
            FundingPolicy::Legacy,
            &[
                (cash, AccountType::Cash, 1_000.),
                (taxable, AccountType::Taxable, 1_000.),
            ],
        );
        let after = spend(&state, 3_000., 500.);
        assert_eq!(after.account(&cash).unwrap().balance(), 0.);
        assert_eq!(after.account(&taxable).unwrap().balance(), 0.);
        assert!((after.unpaid_spending_usd() - 500.).abs() < 1e-9);
        // Paid in full, nothing is reported.
        let after = spend(&state, 1_500., 500.);
        assert!((after.total_balance() - 1_000.).abs() < 1e-9);
        assert_eq!(after.unpaid_spending_usd(), 0.);
    }

    #[test]
    fn a_single_account_falls_by_what_it_paid() {
        let id = AccountId::new();
        let state = book(FundingPolicy::Legacy, &[(id, AccountType::Taxable, 1_000.)]);
        let after = spend(&state, 3_000., 0.);
        assert_eq!(after.total_balance(), 0.);
        assert_eq!(after.account(&id).unwrap().balance(), 0.);
        assert_eq!(after.unpaid_spending_usd(), 2_000.);
    }

    #[test]
    fn a_reserved_account_never_pays_and_what_it_holds_is_not_spent() {
        // Only cash and taxable accounts may pay. The IRA keeps its $10,000,
        // alone or beside an empty taxable account.
        let ira = AccountId::new();
        let taxable = AccountId::new();
        for accounts in [
            vec![(ira, AccountType::TraditionalIra, 10_000.)],
            vec![
                (ira, AccountType::TraditionalIra, 10_000.),
                (taxable, AccountType::Taxable, 0.),
            ],
        ] {
            let state = book(FundingPolicy::UnrestrictedOnly, &accounts);
            let after = spend(&state, 3_000., 1_000.);
            assert_eq!(after.account(&ira).unwrap().balance(), 10_000.);
            assert_eq!(after.total_balance(), 10_000.);
            assert_eq!(after.unpaid_spending_usd(), 2_000.);
        }
    }

    #[test]
    fn unpaid_spending_is_whole_cents() {
        // A cash account of $1,000. Less than half a cent short is nothing;
        // more is a cent, and a larger shortfall is reported to the cent.
        let id = AccountId::new();
        let state = book(FundingPolicy::Legacy, &[(id, AccountType::Cash, 1_000.)]);
        assert_eq!(spend(&state, 1_000.004, 0.).unpaid_spending_usd(), 0.);
        assert_eq!(spend(&state, 1_000.006, 0.).unpaid_spending_usd(), 0.01);
        assert_eq!(spend(&state, 3_000.004, 0.).unpaid_spending_usd(), 2_000.);
    }

    #[test]
    fn each_turn_reports_only_its_own_spending() {
        let id = AccountId::new();
        let state = book(FundingPolicy::Legacy, &[(id, AccountType::Cash, 100.)]);
        let after = spend(&state, 300., 0.);
        assert_eq!(after.unpaid_spending_usd(), 200.);
        let next = spend(&after, 0., 0.);
        assert_eq!(next.unpaid_spending_usd(), 0.);
    }
}
