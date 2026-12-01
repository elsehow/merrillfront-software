//! One dispatch for native cash-flow folds. In pooled mode the caller stages
//! the whole fold, including receipts and the replacement journal, on error.
use super::{RuntimeAccount, purchases::PurchaseProperties, wash_sale::ReplacementJournal};
use cashflow::accounting::AccountingValuation;
use domain::{AccountType, asset_class::AssetClass, id::AccountId, time::Date};
use rust_decimal::prelude::ToPrimitive;
use std::collections::BTreeMap;
use tax::ca::acb_book::Book;

pub(super) struct FlowAccounting<'a> {
    pub at: Date,
    pub valuation: AccountingValuation,
    pub journal: &'a mut ReplacementJournal,
    pub book: Option<&'a mut Book>,
    pub cash_book: Option<&'a mut tax::ca::currency::usd_cash::Book>,
    pub cad_cash_book: Option<&'a mut super::cad_cash::InvestmentCash>,
    pub properties: &'a PurchaseProperties,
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
        if let Some(book) = self.book.as_deref_mut() {
            self.journal
                .match_household_us_staged(accounts, self.at, self.valuation, book)?;
        }
        Ok(result)
    }

    pub fn credit(
        &mut self,
        id: AccountId,
        accounts: &mut BTreeMap<AccountId, RuntimeAccount>,
        amount: f64,
        source: &str,
    ) -> Result<Vec<crate::realization::pooled::PurchasedLot>, &'static str> {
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

    fn uses_bound_custody(&self, id: AccountId, account: &RuntimeAccount) -> bool {
        self.book.as_deref().is_some_and(|book| {
            taxable(account) || book.observed_accounts().any(|(observed, _)| observed == id)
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
    ) -> Result<Vec<crate::realization::pooled::PurchasedLot>, &'static str> {
        if account.account_type == AccountType::Cash
            && account.currency == domain::currency::CurrencyFacet::Usd
            && let Some(book) = self.cash_book.as_deref_mut()
        {
            super::currency_cash::credit(id, account, amount, book, self.valuation)?;
            return Ok(vec![]);
        }
        if account.account_type == AccountType::Cash
            && account.currency == domain::currency::CurrencyFacet::Cad
            && let Some(book) = self.cad_cash_book.as_deref_mut()
        {
            super::cad_cash::credit(id, account, amount, book, self.valuation)?;
            return Ok(vec![]);
        }
        let fx = self
            .valuation
            .cad_to_usd()
            .to_f64()
            .ok_or("invalid purchase FX")?;
        if !self.uses_bound_custody(id, account) {
            let acquired = account.credit_investment(amount, self.at, fx, id, source);
            self.journal.capture(
                id,
                account,
                acquired,
                self.at,
                self.valuation,
                self.book.as_deref_mut(),
            )?;
            return Ok(vec![]);
        }
        if !amount.is_finite() || amount < 0. {
            return Err("invalid funded investment");
        }
        if amount == 0. {
            return Ok(vec![]);
        }
        let equity = amount * f64::from(account.stock_fraction());
        let mut result = vec![];
        for (asset, dollars) in [
            (AssetClass::Equity, equity),
            (AssetClass::Bond, amount - equity),
        ] {
            result.extend(self.purchase(id, account, dollars, asset, source)?);
        }
        Ok(result)
    }

    fn distribution_account(
        &mut self,
        id: AccountId,
        account: &mut RuntimeAccount,
        amount: f64,
        asset: AssetClass,
    ) -> Result<(), &'static str> {
        if !self.uses_bound_custody(id, account) {
            let fx = self
                .valuation
                .cad_to_usd()
                .to_f64()
                .ok_or("invalid distribution FX")?;
            let acquired = account.reinvest_distribution(amount, self.at, fx, id, asset);
            self.journal.capture(
                id,
                account,
                acquired.into_iter().map(|lot| (asset, lot)),
                self.at,
                self.valuation,
                self.book.as_deref_mut(),
            )?;
        } else {
            let source = match asset {
                AssetClass::Equity => "equity-dividend",
                AssetClass::Bond => "bond-interest",
                _ => return Err("unsupported distribution sleeve"),
            };
            self.purchase(id, account, amount, asset, source)?;
        }
        Ok(())
    }

    fn purchase(
        &mut self,
        id: AccountId,
        account: &mut RuntimeAccount,
        dollars: f64,
        asset: AssetClass,
        source: &str,
    ) -> Result<Vec<crate::realization::pooled::PurchasedLot>, &'static str> {
        if !dollars.is_finite() || dollars < 0. {
            return Err("invalid purchase amount");
        }
        if dollars == 0. {
            return Ok(vec![]);
        }
        let properties = self
            .properties
            .get(&id)
            .ok_or("future purchase properties are not admitted")?;
        let book = self
            .book
            .as_deref_mut()
            .ok_or("pooled book is not installed")?;
        for lot in account.lots_iter().filter(|lot| lot.quantity > 0.) {
            if let Some(property) = properties.get(&lot.symbol)
                && book.property_units(id, lot.id)?
                    != (property.property.as_str(), property.shares_per_native_unit)
            {
                return Err(
                    "held instrument differs from admitted future purchase property or units",
                );
            }
        }
        let fx = self
            .valuation
            .cad_to_usd()
            .to_f64()
            .ok_or("invalid purchase FX")?;
        let minted = account.purchase_named_staged(
            asset,
            dollars,
            self.at,
            fx,
            |symbol, sleeve, dollars| {
                Ok(super::purchases::purchase_identity(
                    id, self.at, source, symbol, sleeve, dollars,
                ))
            },
        )?;
        let bindings = minted
            .iter()
            .map(|p| {
                let property = properties
                    .get(&p.symbol)
                    .ok_or("future purchase property is missing")?;
                Ok((
                    p.symbol.clone(),
                    tax::ca::acb_book::PropertyBinding {
                        account: id,
                        lot: p.lot_id,
                        property: property.property.clone(),
                        shares_per_native_unit: property.shares_per_native_unit,
                    },
                ))
            })
            .collect::<Result<_, &'static str>>()?;
        let purchases = crate::realization::pooled::register_purchases_staged(
            id,
            account,
            asset,
            self.valuation,
            minted,
            &bindings,
            book,
        )?;
        self.journal.capture_staged(
            id,
            account,
            purchases.iter().map(|p| (asset, p.lot_id)),
            self.at,
            self.valuation,
            Some(book),
        )?;
        Ok(purchases)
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
        if !self.uses_bound_custody(id, account) {
            return Ok(account.withdraw_for_consumption(
                amount,
                priority,
                self.at,
                self.valuation,
                charitable_inkind,
            ));
        }
        let book = self.book.as_deref_mut().unwrap();
        let receipt = crate::realization::pooled::withdraw_for_consumption_staged(
            id,
            account,
            &crate::realization::pooled::Withdrawal {
                amount,
                priority,
                at: self.at,
                valuation: self.valuation,
                charitable_inkind,
            },
            book,
        )?;
        if let Ok(owner) = book.tax_owner(id) {
            self.journal
                .record_withdrawal(id, owner, &receipt, self.at, self.valuation);
        }
        self.journal
            .match_prior_us_staged(id, account, self.at, self.valuation, Some(book))?;
        Ok(receipt)
    }
}

fn taxable(account: &RuntimeAccount) -> bool {
    matches!(
        account.account_type,
        AccountType::Taxable | AccountType::CaNonRegistered
    )
}
