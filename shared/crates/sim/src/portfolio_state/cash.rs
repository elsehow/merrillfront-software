//! Explicit cash return contracts. These consume the core world's inflation
//! and FX; they do not draw a new path or imply tax treatment for FX disposals.
use super::PortfolioState;
use domain::{AccountType, id::AccountId};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CashGrowth {
    /// Existing buffer/overlay contract: constant purchasing power in the
    /// shared USD price-level numeraire. Not a claim about a broker's yield.
    #[default]
    ConstantReal,
    /// No interest; currency units stay fixed. Inflation reduces real value;
    /// foreign cash additionally changes USD value with the shared world's FX.
    ConstantNominal,
}

impl PortfolioState {
    /// Bind explicit contracts only to already identified cash accounts.
    /// This neither relabels securities as cash nor moves cash out of a broker.
    /// Ownership, opening balances, currency basis and tax admission belong to
    /// their source accounting boundary. All declarations validate before any
    /// contract changes, including when the last account is invalid.
    pub fn install_cash_growth(
        &mut self,
        contracts: &BTreeMap<AccountId, CashGrowth>,
    ) -> Result<(), &'static str> {
        if contracts.is_empty() {
            return Ok(());
        }
        for id in contracts.keys() {
            if self.has_bound_cash(*id) && contracts[id] != CashGrowth::ConstantNominal {
                return Err("bound cash cannot change its nominal currency contract");
            }
            let account = self.accounts.get(id).ok_or("cash account is missing")?;
            if account.account_type != AccountType::Cash || account.purchase_policy.is_some() {
                return Err(
                    "cash return contract requires a cash account without a purchase basket",
                );
            }
            if account.equity.lots.iter().any(|lot| lot.quantity > 0.) {
                return Err("cash return contract cannot contain an equity position");
            }
            if account.overlay_managed {
                return Err("an overlay owns its cash return contract");
            }
        }
        for (id, contract) in contracts {
            let account = self.accounts.get_mut(id).unwrap();
            account.cash_growth = *contract;
            // The legacy lots-free constructor places an uninvested balance
            // in the equity value field. Explicit cash admission corrects the
            // exposure classification without inventing a security or trade.
            account
                .bond
                .set_value(account.bond.value() + account.equity.value());
            account.equity.set_value(0.);
        }
        self.recompute_aggregate_cache();
        Ok(())
    }

    pub fn cash_growth(&self, id: AccountId) -> Option<CashGrowth> {
        self.accounts
            .get(&id)
            .filter(|a| a.account_type == AccountType::Cash)
            .map(|a| a.cash_growth)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::portfolio_state::RuntimeAccount;
    use domain::{
        currency::{CurrencyFacet, ExchangeRate},
        time::{Date, Timestamp},
    };
    use rust_decimal::Decimal;

    fn state_with(accounts: BTreeMap<AccountId, (f64, f32, AccountType)>) -> PortfolioState {
        let mut state = PortfolioState::new(0., 0.);
        state.accounts = accounts
            .into_iter()
            .map(|(id, (balance, equity, kind))| {
                (id, RuntimeAccount::from_scalar(balance, equity, kind))
            })
            .collect();
        state.recompute_aggregate_cache();
        state
    }

    #[test]
    fn native_cash_keeps_currency_units_and_uses_shared_inflation_and_fx() {
        let usd = AccountId::new();
        let cad = AccountId::new();
        let compatibility = AccountId::new();
        let mut state = state_with(BTreeMap::from([
            (usd, (2000., 0., AccountType::Cash)),
            (cad, (3000., 0., AccountType::Cash)),
            (compatibility, (1000., 0., AccountType::Cash)),
        ]));
        state.accounts.get_mut(&cad).unwrap().currency = CurrencyFacet::Cad;
        state
            .install_cash_growth(&BTreeMap::from([
                (usd, CashGrowth::ConstantNominal),
                (cad, CashGrowth::ConstantNominal),
            ]))
            .unwrap();
        let at = Timestamp::from_date(Date::from_ymd(2026, 10, 1).unwrap());
        state.set_cad_to_usd(Some(ExchangeRate::new(Decimal::new(75, 2), at)));
        let original_units = state.account(&usd).unwrap().bond.lots[0].quantity;
        // Large stock/bond shocks have no effect. Only the SAME world's CPI
        // changes today's-dollar value; no additional market sampling occurs.
        state.grow_with_nominal_contracts(0.8, -0.4, 0.1, &BTreeMap::new());
        assert!((state.account(&usd).unwrap().balance() * 1.1 - 2000.).abs() < 1e-9);
        assert!((state.account(&cad).unwrap().balance() * 1.1 - 3000.).abs() < 1e-9);
        assert_eq!(state.account(&compatibility).unwrap().balance(), 1000.);
        assert_eq!(
            state.account(&usd).unwrap().bond.lots[0].quantity,
            original_units
        );
        state.set_cad_to_usd(Some(ExchangeRate::new(Decimal::new(8, 1), at)));
        assert!((state.total_balance() - (2000. + 3000. * 0.8) / 1.1 - 1000.).abs() < 1e-9);
        state.grow_with_nominal_contracts(-0.5, 0.3, -0.05, &BTreeMap::new());
        assert!((state.account(&usd).unwrap().balance() * 1.1 * 0.95 - 2000.).abs() < 1e-9);
    }

    #[test]
    fn cash_contract_admission_is_atomic_and_does_not_relabel_investments() {
        let cash = AccountId::new();
        let investment = AccountId::new();
        let mut state = state_with(BTreeMap::from([
            (cash, (2000., 0., AccountType::Cash)),
            (investment, (1000., 0., AccountType::Taxable)),
        ]));
        let before = state.clone();
        assert!(
            state
                .install_cash_growth(&BTreeMap::from([
                    (cash, CashGrowth::ConstantNominal),
                    (investment, CashGrowth::ConstantNominal),
                ]))
                .is_err()
        );
        assert_eq!(state, before);
        let overlay = AccountId::new();
        state.accounts.insert(
            overlay,
            RuntimeAccount::hedge_cash(500., CurrencyFacet::Usd),
        );
        assert!(
            state
                .install_cash_growth(&BTreeMap::from([(overlay, CashGrowth::ConstantNominal)]))
                .is_err()
        );
        assert!(
            state
                .install_cash_growth(&BTreeMap::from([(
                    AccountId::new(),
                    CashGrowth::ConstantNominal
                )]))
                .is_err()
        );
    }
}
