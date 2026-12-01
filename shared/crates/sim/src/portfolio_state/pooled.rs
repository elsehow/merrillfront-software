//! Persistent owner-wide Canadian book in the shared native portfolio state.
//! Admission is explicit. Flows still being migrated reject this mode rather
//! than silently modifying runtime custody without updating the tax book.
use super::PortfolioState;
use domain::{
    AccountType,
    currency::{Currency, USD},
    id::{AccountId, MemberId},
    time::Date,
};
use rust_decimal::prelude::ToPrimitive;
use tax::ca::acb_book::Book;

/// One custody invariant for both installed-book folds and external-book
/// transactions. Check every bound account, including untouched retirement
/// accounts, against the same staged book before committing household state.
pub(super) fn validate_bound_accounts(
    source: &std::collections::BTreeMap<AccountId, super::RuntimeAccount>,
    accounts: &std::collections::BTreeMap<AccountId, super::RuntimeAccount>,
    book: &Book,
) -> Result<(), &'static str> {
    for (id, _) in book.tax_accounts().chain(book.observed_accounts()) {
        let before = source.get(&id).ok_or("pooled account is missing")?;
        let after = accounts.get(&id).ok_or("pooled account is missing")?;
        crate::realization::pooled::validate_custody_account(id, after, book)?;
        crate::realization::pooled::validate_result(id, before, after, book)?;
    }
    Ok(())
}

pub(super) fn validate_continuation(book: &Book) -> Result<(), &'static str> {
    for (account, _) in book.observed_accounts() {
        // Opening/restore use the same supported pricing boundary. Older
        // custody-only records remain evidence, not an inferred USD account.
        if book.account_currency(account)? != domain::currency::CurrencyFacet::Usd {
            return Err("observed custody continuation requires USD source currency");
        }
    }
    Ok(())
}

impl PortfolioState {
    /// The same native fold and funding rules, with atomic custody, pooled cost,
    /// original acquisition capture and sale receipts across all accounts.
    pub fn try_fold_bound_accounts(
        &mut self,
        fold: super::AccountFold<'_>,
    ) -> Result<(), &'static str> {
        if !fold.income.is_finite() || fold.income < 0. {
            return Err("negative saved income needs an explicit funded withdrawal");
        }
        self.pooled_state_transaction(|staged| staged.fold_accounts_staged(fold))
    }

    pub(super) fn pooled_state_transaction<T>(
        &mut self,
        apply: impl FnOnce(&mut Self) -> Result<T, &'static str>,
    ) -> Result<T, &'static str> {
        self.validate_usd_cash()?;
        let book = self
            .pooled_book
            .as_ref()
            .ok_or("pooled book is not installed")?;
        validate_bound_accounts(&self.accounts, &self.accounts, book)?;
        let mut staged = self.clone();
        let result = apply(&mut staged)?;
        let book = staged.pooled_book.as_ref().unwrap();
        validate_bound_accounts(&self.accounts, &staged.accounts, book)?;
        staged.validate_usd_cash()?;
        *self = staged;
        Ok(result)
    }

    /// Atomic across the entire attribution: a rejected later destination must
    /// not leave an earlier account credited. Unknown destinations retain the
    /// existing exogenous-credit no-op convention.
    pub fn try_apply_bound_exogenous_credit(
        &mut self,
        attribution: &std::collections::BTreeMap<AccountId, Currency<USD>>,
        at: Date,
    ) -> Result<(), &'static str> {
        self.pooled_state_transaction(|staged| {
            let valuation = staged.accounting_valuation();
            let mut accounting = super::accounting_flow::FlowAccounting {
                at,
                valuation,
                journal: &mut staged.replacement_journal,
                book: staged.pooled_book.as_mut(),
                cash_book: staged.usd_cash_book.as_mut(),
                cad_cash_book: staged.cad_cash_book.as_mut(),
                properties: &staged.pooled_purchase_properties,
            };
            for (id, amount) in attribution {
                if !staged.accounts.contains_key(id) {
                    continue;
                }
                let amount = amount.to_f64_lossy();
                if amount > 0. {
                    accounting.credit(*id, &mut staged.accounts, amount, "exogenous")?;
                }
            }
            staged.recompute_aggregate_cache();
            Ok(())
        })
    }

    /// Bind future purchases to caller-established properties before allowing
    /// automated reinvestment. Admission is atomic and immutable per account.
    pub fn install_pooled_purchase_properties(
        &mut self,
        properties: &super::purchases::PurchaseProperties,
    ) -> Result<(), &'static str> {
        let book = self
            .pooled_book
            .as_ref()
            .ok_or("pooled book is not installed")?;
        for (id, declared) in properties {
            let account = self.accounts.get(id).ok_or("purchase account is missing")?;
            crate::realization::pooled::validate_custody_account(*id, account, book)?;
            crate::realization::pooled::validate_result(*id, account, account, book)?;
            let policy = account
                .purchase_policy
                .as_ref()
                .ok_or("named purchase policy is absent")?;
            if declared.len() != policy.equity.len() + policy.bond.len()
                || policy
                    .equity
                    .keys()
                    .chain(policy.bond.keys())
                    .any(|symbol| !declared.contains_key(symbol))
                || declared.values().any(|p| {
                    p.property.trim().is_empty()
                        || p.shares_per_native_unit <= rust_decimal::Decimal::ZERO
                })
            {
                return Err("future purchase properties must cover the exact instrument baskets");
            }
            if self
                .pooled_purchase_properties
                .get(id)
                .is_some_and(|prior| prior != declared)
            {
                return Err("future purchase properties changed after admission");
            }
            for lot in account.lots_iter().filter(|l| l.quantity > 0.) {
                if let Some(property) = declared.get(&lot.symbol)
                    && book.property_units(*id, lot.id)?
                        != (property.property.as_str(), property.shares_per_native_unit)
                {
                    return Err(
                        "future purchase property or native unit differs from held instrument",
                    );
                }
            }
        }
        std::sync::Arc::make_mut(&mut self.pooled_purchase_properties).extend(properties.clone());
        Ok(())
    }

    /// Caller-funded saving/credit using the existing allocation, named basket,
    /// quotes, deterministic minting and replacement journal. One transaction
    /// covers both sleeves, including any late purchase/matching failure.
    pub fn credit_bound_investment(
        &mut self,
        id: AccountId,
        amount: f64,
        at: Date,
        source: &str,
    ) -> Result<Vec<crate::realization::pooled::PurchasedLot>, &'static str> {
        if !amount.is_finite() || amount <= 0. {
            return Err("funded investment must be positive and finite");
        }
        let state_properties = self.pooled_purchase_properties.clone();
        if !state_properties.contains_key(&id) {
            return Err("future purchase properties are not admitted");
        }
        let valuation = self.accounting_valuation();
        self.with_pooled_book(|state, book| {
            state.pooled_accounts_transaction(valuation, book, |accounts, journal, book| {
                super::accounting_flow::FlowAccounting {
                    at,
                    valuation,
                    journal,
                    book: Some(book),
                    cash_book: None,
                    cad_cash_book: None,
                    properties: &state_properties,
                }
                .credit(id, accounts, amount, source)
            })
        })
    }

    pub fn pooled_book(&self) -> Option<&Book> {
        self.pooled_book.as_ref()
    }

    /// Bind a validated source book once. All native taxable accounts and all
    /// bound custody accounts must agree. Observed retirement accounts require
    /// explicit USD source currency and receive no taxable cost pool. Property
    /// identity, unit conversion and withdrawal eligibility are not inferred.
    pub fn install_pooled_book(&mut self, book: Book) -> Result<(), &'static str> {
        use crate::realization::pooled::{
            validate_account, validate_custody_account, validate_result,
        };
        if self.pooled_book.is_some() {
            return Err("pooled book is already installed");
        }
        validate_continuation(&book)?;
        for (id, account) in &self.accounts {
            if matches!(
                account.account_type,
                AccountType::Taxable | AccountType::CaNonRegistered
            ) {
                validate_account(*id, account, &book)?;
                validate_result(*id, account, account, &book)?;
            }
        }
        let mut accounts = self.accounts.clone();
        let level = self.accounting_valuation().usd_price_level();
        for (id, _) in book.tax_accounts().chain(book.observed_accounts()) {
            let account = accounts
                .get_mut(&id)
                .ok_or("pooled account is absent from runtime custody")?;
            validate_custody_account(id, account, &book)?;
            validate_result(id, account, account, &book)?;
            if book.tax_owner(id).is_err() {
                continue;
            }
            for lot in account
                .equity
                .lots
                .iter_mut()
                .chain(&mut account.bond.lots)
                .filter(|lot| lot.quantity > 0.)
            {
                lot.basis.ca_per_unit = book
                    .basis_for_lot(id, lot.id)?
                    .amount()
                    .checked_div(level)
                    .and_then(|basis| basis.to_f64())
                    .ok_or("pooled native basis is unrepresentable")?;
            }
        }
        self.accounts = accounts;
        self.pooled_book = Some(book);
        Ok(())
    }

    // Every callee is an atomic transaction. On an ordinary error both account
    // state and Book are restored; the book remains attached to this path.
    pub(super) fn with_pooled_book<T>(
        &mut self,
        apply: impl FnOnce(&mut Self, &mut Book) -> Result<T, &'static str>,
    ) -> Result<T, &'static str> {
        let mut book = self
            .pooled_book
            .take()
            .ok_or("pooled book is not installed")?;
        let result = apply(self, &mut book);
        self.pooled_book = Some(book);
        result
    }

    /// Current Canadian cost in the runtime's real-CAD accounting coordinate.
    /// A pooled book is authoritative even when another account's acquisition
    /// changed common cost after this account's displayed basis was materialized.
    pub(crate) fn current_ca_cost(&self, id: AccountId) -> Result<f64, &'static str> {
        let held = self
            .accounts
            .get(&id)
            .ok_or("Canadian cost account is missing")?;
        let Some(book) = &self.pooled_book else {
            return Ok(held
                .lots_iter()
                .map(|lot| lot.quantity * lot.basis.ca_per_unit)
                .sum());
        };
        crate::realization::pooled::validate_result(id, held, held, book)?;
        let nominal = held.lots_iter().filter(|lot| lot.quantity > 0.).try_fold(
            rust_decimal::Decimal::ZERO,
            |total, lot| {
                let units = book.native_position(id, lot.id)?.1;
                book.basis_for_lot(id, lot.id)?
                    .amount()
                    .checked_mul(units)
                    .and_then(|cost| total.checked_add(cost))
                    .ok_or("Canadian cost overflow")
            },
        )?;
        nominal
            .checked_div(self.accounting_valuation().usd_price_level())
            .and_then(|cost| cost.to_f64())
            .ok_or("Canadian cost is unrepresentable")
    }

    pub(super) fn require_unpooled(&self, operation: &str) {
        assert!(
            self.pooled_book.is_none(),
            "pooled accounting is not yet connected to {operation}"
        );
    }

    pub(super) fn require_unpooled_account(&self, id: AccountId, operation: &str) {
        if self.has_bound_cash(id)
            || self
                .pooled_book
                .as_ref()
                .is_some_and(|book| book.custody_owner(id).is_ok())
            || self.accounts.get(&id).is_some_and(|account| {
                matches!(
                    account.account_type,
                    AccountType::Taxable | AccountType::CaNonRegistered
                )
            })
        {
            self.require_unpooled(operation);
        }
    }

    pub fn credit_bound_purchase(
        &mut self,
        account: AccountId,
        request: crate::realization::pooled::Purchase,
    ) -> Result<Vec<crate::realization::pooled::PurchasedLot>, &'static str> {
        self.with_pooled_book(|state, book| state.credit_pooled_purchase(account, request, book))
    }

    pub fn rebalance_bound(
        &mut self,
        account: AccountId,
        request: crate::realization::pooled::Rebalance,
    ) -> Result<crate::realization::pooled::Rebalanced, &'static str> {
        self.with_pooled_book(|state, book| state.rebalance_pooled(account, request, book))
    }

    /// Bind the existing planner's turnover to admitted instruments. Reserve
    /// path-local purchase IDs transactionally; a failed trade consumes none.
    pub fn rebalance_bound_automatically(
        &mut self,
        id: AccountId,
        plan: crate::rebalance::RebalancePlan,
        at: Date,
        seed: u64,
        counter: &mut u64,
    ) -> Result<crate::realization::pooled::Rebalanced, &'static str> {
        use domain::{asset_class::AssetClass, id::LotId};
        let mut next = *counter;
        let mut bindings = std::collections::BTreeMap::new();
        if plan != crate::rebalance::RebalancePlan::default() {
            let account = self
                .accounts
                .get(&id)
                .ok_or("rebalance account is missing")?;
            let policy = account
                .purchase_policy
                .as_ref()
                .ok_or("named purchase policy is absent")?;
            let properties = self
                .pooled_purchase_properties
                .get(&id)
                .ok_or("future purchase properties are not admitted")?;
            let book = self
                .pooled_book
                .as_ref()
                .ok_or("pooled book is not installed")?;
            for lot in account.lots_iter().filter(|lot| lot.quantity > 0.) {
                if let Some(property) = properties.get(&lot.symbol)
                    && book.property_units(id, lot.id)?
                        != (property.property.as_str(), property.shares_per_native_unit)
                {
                    return Err("rebalance instrument differs from admitted property or units");
                }
            }
            let asset = if plan.equity_sell > 0. {
                AssetClass::Bond
            } else {
                AssetClass::Equity
            };
            for symbol in policy.basket(asset).keys() {
                let property = properties
                    .get(symbol)
                    .ok_or("rebalance purchase property is missing")?;
                let lot = LotId::from_path_local(seed, next);
                next = next
                    .checked_add(1)
                    .ok_or("rebalance purchase identity overflow")?;
                bindings.insert(
                    symbol.clone(),
                    tax::ca::acb_book::PropertyBinding {
                        account: id,
                        lot,
                        property: property.property.clone(),
                        shares_per_native_unit: property.shares_per_native_unit,
                    },
                );
            }
        }
        let result = self.rebalance_bound(
            id,
            crate::realization::pooled::Rebalance {
                plan,
                at,
                valuation: self.accounting_valuation(),
                bindings,
            },
        )?;
        *counter = next;
        Ok(result)
    }

    /// Execute the shared reserve-funding plan as one custody/cash transaction.
    /// Only unrestricted USD accounts may establish this USD cash reserve.
    pub(crate) fn fund_bound_cash_buffer(
        &mut self,
        at: Date,
    ) -> Result<Vec<(AccountId, crate::realization::AccountWithdrawal)>, &'static str> {
        self.pooled_state_transaction(|state| {
            let Some(buffer) = state.cash_buffer else {
                return Ok(vec![]);
            };
            if buffer.currency != domain::currency::CurrencyFacet::Usd {
                return Err("pooled reserve funding requires a USD cash buffer");
            }
            let plan = crate::runner::plan_buffer_topup(state);
            // Existing currency transfers preserve historical cost. Commit
            // them inside this outer transaction before security-sale proceeds.
            let mut sales = vec![];
            for (id, asset, amount) in plan {
                if state.has_bound_cash(id) {
                    state.transfer_currency_cash(id, buffer.account_id, amount)?;
                } else {
                    sales.push((id, asset, amount));
                }
            }
            let valuation = state.accounting_valuation();
            let mut accounting = super::accounting_flow::FlowAccounting {
                at,
                valuation,
                journal: &mut state.replacement_journal,
                book: state.pooled_book.as_mut(),
                cash_book: state.usd_cash_book.as_mut(),
                cad_cash_book: state.cad_cash_book.as_mut(),
                properties: &state.pooled_purchase_properties,
            };
            let mut receipts = vec![];
            let mut funded = 0.;
            for (id, asset, amount) in sales {
                let account = state
                    .accounts
                    .get_mut(&id)
                    .ok_or("reserve funding account is missing")?;
                if !matches!(
                    account.account_type,
                    AccountType::Taxable | AccountType::CaNonRegistered | AccountType::Cash
                ) || account.currency != domain::currency::CurrencyFacet::Usd
                {
                    return Err("reserve funding requires an unrestricted USD source");
                }
                let priority = match asset {
                    domain::asset_class::AssetClass::Equity => {
                        crate::withdrawal_sourcing::SleevePriority::EquityFirst
                    }
                    domain::asset_class::AssetClass::Bond => {
                        crate::withdrawal_sourcing::SleevePriority::BondFirst
                    }
                    _ => return Err("unsupported reserve funding sleeve"),
                };
                let receipt = accounting.withdraw(id, &mut state.accounts, amount, priority, 0.)?;
                funded += receipt.amount;
                receipts.push((id, receipt));
            }
            accounting.reserve_credit(buffer.account_id, &mut state.accounts, funded)?;
            state.recompute_aggregate_cache();
            Ok(receipts)
        })
    }

    pub fn withdraw_bound_for_consumption(
        &mut self,
        account: AccountId,
        request: crate::realization::pooled::Withdrawal,
    ) -> Result<crate::realization::AccountWithdrawal, &'static str> {
        self.with_pooled_book(|state, book| {
            state.withdraw_pooled_for_consumption(account, request, book)
        })
    }

    pub fn withdraw_bound_for_tax(
        &mut self,
        account: AccountId,
        amount: Currency<USD>,
        at: Date,
    ) -> Result<crate::realization::AccountWithdrawal, &'static str> {
        let valuation = self.accounting_valuation();
        self.with_pooled_book(|state, book| {
            state.withdraw_pooled_for_tax(account, amount, at, valuation, book)
        })
    }

    pub(crate) fn roll_over_bound_accounts(
        &mut self,
        from: MemberId,
        to: MemberId,
        at: Date,
        structure: &mut std::collections::BTreeMap<AccountId, portfolio::Account>,
    ) -> Result<Vec<AccountId>, &'static str> {
        self.with_pooled_book(|state, book| {
            state.roll_over_pooled_accounts(from, to, at, structure, book)
        })
    }
}
