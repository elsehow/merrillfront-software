//! One dispatch for native cash-flow folds. The caller stages the whole fold,
//! including receipts and the replacement journal, on error.
use super::{RuntimeAccount, wash_sale::ReplacementJournal};
use cashflow::accounting::AccountingValuation;
use domain::{AccountType, asset_class::AssetClass, id::AccountId, time::Date};
use rust_decimal::prelude::ToPrimitive;
use std::collections::BTreeMap;

pub(super) struct FlowAccounting<'a> {
    pub at: Date,
    pub valuation: AccountingValuation,
    pub journal: &'a mut ReplacementJournal,
    /// The path's proved books, which take each match as it is made.
    pub books: &'a super::proved::Beside,
    /// Whether the purchases this flow makes wait for the books until the
    /// month's spending sales have reached them: in the month's fold, whose
    /// sales the runner sells on the books once the fold is done
    /// (`emit_consumption_receipts`), and whose purchases come after them.
    pub defer_purchases: bool,
    pub cash_book: Option<&'a mut tax::ca::currency::usd_cash::Book>,
    pub cad_cash_book: Option<&'a mut super::cad_cash::InvestmentCash>,
}

impl FlowAccounting<'_> {
    /// The caller stages the household. Keep the whole account map available
    /// at every event boundary: replacement accounting can affect another
    /// account before its next withdrawal or purchase in this same fold.
    fn account_event<T>(
        &mut self,
        accounts: &mut BTreeMap<AccountId, RuntimeAccount>,
        id: AccountId,
        apply: impl FnOnce(&mut Self, &mut RuntimeAccount) -> Result<T, &'static str>,
    ) -> Result<T, &'static str> {
        let account = accounts.get_mut(&id).ok_or("cashflow account is missing")?;
        let result = apply(self, account)?;
        self.journal.settle_unbound(
            accounts,
            portfolio::TaxCountry::Us,
            self.at,
            self.valuation,
        )?;
        let level = self
            .valuation
            .usd_price_level()
            .to_f64()
            .expect("a price level is a number");
        self.books
            .take_matches(self.journal, accounts, level, !self.defer_purchases);
        Ok(result)
    }

    pub fn credit(
        &mut self,
        id: AccountId,
        accounts: &mut BTreeMap<AccountId, RuntimeAccount>,
        amount: f64,
        source: &str,
    ) -> Result<(), &'static str> {
        self.account_event(accounts, id, |flow, account| {
            flow.credit_account(id, account, amount, source)
        })
    }

    pub fn distribution(
        &mut self,
        id: AccountId,
        accounts: &mut BTreeMap<AccountId, RuntimeAccount>,
        amount: f64,
        asset: AssetClass,
    ) -> Result<(), &'static str> {
        self.account_event(accounts, id, |flow, account| {
            flow.distribution_account(id, account, amount, asset)
        })
    }

    pub fn reserve_credit(
        &mut self,
        id: AccountId,
        accounts: &mut BTreeMap<AccountId, RuntimeAccount>,
        amount: f64,
    ) -> Result<(), &'static str> {
        self.account_event(accounts, id, |flow, account| {
            flow.reserve_credit_account(id, account, amount)
        })
    }

    pub fn withdraw(
        &mut self,
        id: AccountId,
        accounts: &mut BTreeMap<AccountId, RuntimeAccount>,
        amount: f64,
        priority: crate::withdrawal_sourcing::SleevePriority,
        charitable_inkind: f64,
    ) -> Result<crate::realization::AccountWithdrawal, &'static str> {
        self.account_event(accounts, id, |flow, account| {
            flow.withdraw_account(id, account, amount, priority, charitable_inkind)
        })
    }

    fn reserve_credit_account(
        &mut self,
        id: AccountId,
        account: &mut RuntimeAccount,
        amount: f64,
    ) -> Result<(), &'static str> {
        if self.cash_book.is_some() || self.cad_cash_book.is_some() {
            self.credit_account(id, account, amount, "reserve")?;
        } else {
            account.credit_cash(amount);
        }
        Ok(())
    }

    fn credit_account(
        &mut self,
        id: AccountId,
        account: &mut RuntimeAccount,
        amount: f64,
        source: &str,
    ) -> Result<(), &'static str> {
        if account.account_type == AccountType::Cash
            && account.currency == domain::currency::CurrencyFacet::Usd
            && let Some(book) = self.cash_book.as_deref_mut()
        {
            super::currency_cash::credit(id, account, amount, book, self.valuation)?;
            return Ok(());
        }
        if account.account_type == AccountType::Cash
            && account.currency == domain::currency::CurrencyFacet::Cad
            && let Some(book) = self.cad_cash_book.as_deref_mut()
        {
            super::cad_cash::credit(id, account, amount, book, self.valuation)?;
            return Ok(());
        }
        let fx = self
            .valuation
            .cad_to_usd()
            .to_f64()
            .ok_or("invalid purchase FX")?;
        let acquired = account.credit_investment(amount, self.at, fx, id, source);
        self.journal
            .capture_staged(id, account, acquired, self.at, self.valuation)
    }

    fn distribution_account(
        &mut self,
        id: AccountId,
        account: &mut RuntimeAccount,
        amount: f64,
        asset: AssetClass,
    ) -> Result<(), &'static str> {
        let fx = self
            .valuation
            .cad_to_usd()
            .to_f64()
            .ok_or("invalid distribution FX")?;
        let acquired = account.reinvest_distribution(amount, self.at, fx, id, asset);
        self.journal.capture_staged(
            id,
            account,
            acquired.into_iter().map(|lot| (asset, lot)),
            self.at,
            self.valuation,
        )
    }

    fn withdraw_account(
        &mut self,
        id: AccountId,
        account: &mut RuntimeAccount,
        amount: f64,
        priority: crate::withdrawal_sourcing::SleevePriority,
        charitable_inkind: f64,
    ) -> Result<crate::realization::AccountWithdrawal, &'static str> {
        if account.account_type == AccountType::Cash
            && account.currency == domain::currency::CurrencyFacet::Usd
            && let Some(book) = self.cash_book.as_deref_mut()
        {
            if !amount.is_finite() || amount < 0. {
                return Err("invalid USD cash withdrawal");
            }
            return super::currency_cash::withdraw(
                id,
                account,
                domain::currency::Currency::from_f64_retain(amount),
                book,
                self.valuation,
            );
        }
        if account.account_type == AccountType::Cash
            && account.currency == domain::currency::CurrencyFacet::Cad
            && let Some(book) = self.cad_cash_book.as_deref_mut()
        {
            if !amount.is_finite() || amount < 0. {
                return Err("invalid CAD cash withdrawal");
            }
            return super::cad_cash::withdraw(
                id,
                account,
                domain::currency::Currency::from_f64_retain(amount),
                book,
                self.valuation,
            );
        }
        let level = self
            .valuation
            .usd_price_level()
            .to_f64()
            .expect("a price level is a number");
        let chooser = super::proved::Chooser::of(
            self.books,
            id,
            (account.account_type, account.overlay_managed),
            self.journal.account_owners().get(&id),
            level,
        );
        Ok(account.withdraw_for_consumption_chosen(
            amount,
            priority,
            self.at,
            self.valuation,
            charitable_inkind,
            &chooser,
        ))
    }
}
