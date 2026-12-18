use super::PortfolioState;
use crate::opening_sales::fund_history::FundHistory;
use domain::{AccountType, currency::CurrencyFacet, time::Date};
use rust_decimal::prelude::ToPrimitive;

impl PortfolioState {
    /// Opening-only hydration. The immutable source is also used before
    /// candidate execution; install before replacement history can partition
    /// source lots. Does not realize income or re-credit historical payouts.
    /// `scale`: the shares of its property each native unit of a lot is.
    pub(crate) fn install_opening_fund_history(
        &mut self,
        source: &FundHistory,
        at: Date,
        scale: &dyn Fn(
            domain::id::AccountId,
            domain::id::LotId,
            &domain::symbol::Symbol,
        ) -> Result<rust_decimal::Decimal, &'static str>,
    ) -> Result<(), &'static str> {
        let mut staged = Vec::new();
        for id in source.accounts() {
            let account = self
                .accounts
                .get(&id)
                .ok_or("opening fund account is absent")?;
            if !matches!(
                account.account_type,
                AccountType::Taxable | AccountType::CaNonRegistered
            ) || account.currency != CurrencyFacet::Usd
            {
                return Err("opening RIC history requires a USD taxable account");
            }
            for lot in account.equity.lots.iter().chain(&account.bond.lots) {
                if !source.contains(id, &lot.symbol) {
                    continue;
                }
                if lot.fund_history.is_some() {
                    return Err("opening fund history is already installed");
                }
                let scale = scale(id, lot.id, &lot.symbol)?
                    .to_f64()
                    .ok_or("opening fund share conversion cannot be displayed")?;
                let history = source.for_lot(id, &lot.symbol, lot.purchased_at, at, scale)?;
                staged.push((id, lot.id, history));
            }
        }
        for (account, id, history) in staged {
            let account = self.accounts.get_mut(&account).unwrap();
            let lot = account
                .equity
                .lots
                .iter_mut()
                .chain(&mut account.bond.lots)
                .find(|lot| lot.id == id)
                .unwrap();
            lot.fund_history = history;
        }
        Ok(())
    }
}
