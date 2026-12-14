//! Paying an insurance premium, as `shared/spec` pays a need
//! (`Merrillfront/Simulator/Funding/Spec.lean`, `fund`): from a list of accounts in
//! order, each giving all it holds or what is still due, and reporting what
//! they cannot pay. The list is the account the policy picked, then every
//! other account that may pay a premium (`can_pay_premium`), by the shared
//! drain tier and then id, as a tax bill is paid. A premium realizes nothing.
use super::PortfolioState;
use super::funding::tax_drain_tier;
use domain::currency::{Currency, USD};
use domain::id::AccountId;
use domain::time::Date;
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use std::collections::BTreeMap;

impl PortfolioState {
    /// Start a turn's payments with nothing unpaid.
    pub(crate) fn clear_unpaid_premiums(&mut self) {
        self.unpaid_premiums = 0.;
    }

    /// What this turn's premiums left unpaid, in USD: what was due less what
    /// the accounts that may pay held. Zero when every premium was paid.
    pub fn unpaid_premiums_usd(&self) -> f64 {
        self.unpaid_premiums
    }

    /// Pay a premium drawn on `picked`. The picked account pays first; what it
    /// cannot pay comes from the next account that may, and what none can pay
    /// is added to [`Self::unpaid_premiums_usd`].
    ///
    /// Returns the sales that paid it, for the caller to report and take off
    /// the proved books ([`Self::apply_exogenous_debit`]).
    pub fn pay_premium(
        &mut self,
        picked: &BTreeMap<AccountId, Currency<USD>>,
        at: Date,
    ) -> Vec<(AccountId, crate::realization::AccountWithdrawal)> {
        let due: Decimal = picked.values().map(|amount| amount.amount()).sum();
        if due <= Decimal::ZERO {
            return Vec::new();
        }
        let mut ranked: Vec<_> = self
            .accounts()
            .filter(|(id, account)| self.can_pay_premium(id) && account.balance() > 0.)
            .filter_map(|(id, account)| {
                let named = picked.contains_key(id);
                let tier = tax_drain_tier(Some(&account.account_type));
                (named || tier < 5).then_some((!named, tier, *id))
            })
            .collect();
        ranked.sort();
        let mut remaining = due;
        let mut paid = BTreeMap::new();
        for (_, _, id) in ranked {
            if remaining <= Decimal::ZERO {
                break;
            }
            let held = Currency::<USD>::from_f64_retain(self.accounts[&id].balance()).amount();
            let take = remaining.min(held);
            paid.insert(id, Currency::new(take));
            remaining -= take;
        }
        let receipts = self.debit_selling(&paid, at);
        if remaining > Decimal::ZERO {
            self.unpaid_premiums += remaining.to_f64().expect("a premium is a finite amount");
        }
        receipts
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::portfolio_state::funding::FundingPolicy;
    use domain::AccountType;

    fn book(policy: FundingPolicy, accounts: &[(AccountId, AccountType, f64)]) -> PortfolioState {
        let mut state = PortfolioState::default();
        for (id, kind, cash) in accounts {
            state.accounts.insert(
                *id,
                crate::portfolio_state::RuntimeAccount::from_scalar(*cash, 0., *kind),
            );
        }
        state.recompute_aggregate_cache();
        state.set_funding_policy(policy);
        state
    }

    fn day() -> Date {
        Date::from_ymd(2030, 1, 1).unwrap()
    }

    fn due(id: AccountId, amount: i64) -> BTreeMap<AccountId, Currency<USD>> {
        BTreeMap::from([(id, Currency::new(Decimal::from(amount)))])
    }

    #[test]
    fn the_picked_account_pays_first_and_the_next_pays_the_rest() {
        let taxable = AccountId::new();
        let cash = AccountId::new();
        let mut state = book(
            FundingPolicy::Legacy,
            &[
                (taxable, AccountType::Taxable, 100.),
                (cash, AccountType::Cash, 5_000.),
            ],
        );
        state.pay_premium(&due(taxable, 500), day());
        assert_eq!(state.account(&taxable).unwrap().balance(), 0.);
        assert_eq!(state.account(&cash).unwrap().balance(), 4_600.);
        assert_eq!(state.unpaid_premiums_usd(), 0.);
    }

    #[test]
    fn paying_part_of_an_account_held_in_one_sleeve_leaves_no_negative_sleeve() {
        // Found by the spec comparison: scaling the equity sleeve down rounded
        // it above the target, and the empty bond sleeve went negative.
        let taxable = AccountId::new();
        let mut state = PortfolioState::default();
        state.accounts.insert(
            taxable,
            crate::portfolio_state::RuntimeAccount::from_scalar(
                15_944.84,
                1.,
                AccountType::Taxable,
            ),
        );
        state.recompute_aggregate_cache();
        state.pay_premium(
            &BTreeMap::from([(taxable, Currency::new(Decimal::new(1_390_455, 2)))]),
            day(),
        );
        let account = state.account(&taxable).unwrap();
        assert!(account.bond.value() >= 0.);
        assert!((account.balance() - 2_040.29).abs() < 1e-9);
        assert_eq!(state.unpaid_premiums_usd(), 0.);
    }

    #[test]
    fn a_reserved_account_never_pays_and_the_rest_is_reported() {
        let taxable = AccountId::new();
        let ira = AccountId::new();
        let mut state = book(
            FundingPolicy::UnrestrictedOnly,
            &[
                (taxable, AccountType::Taxable, 100.),
                (ira, AccountType::TraditionalIra, 50_000.),
            ],
        );
        state.pay_premium(&due(taxable, 105), day());
        assert_eq!(state.account(&taxable).unwrap().balance(), 0.);
        assert_eq!(state.account(&ira).unwrap().balance(), 50_000.);
        assert_eq!(state.unpaid_premiums_usd(), 5.);
        state.clear_unpaid_premiums();
        assert_eq!(state.unpaid_premiums_usd(), 0.);
    }
}
