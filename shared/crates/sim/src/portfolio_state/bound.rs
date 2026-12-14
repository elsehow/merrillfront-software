//! Cash-flow operations as one validated transaction: a state keeping
//! currency books must agree with its accounts' balances after each one, so
//! each is staged on a copy and kept only if it succeeds.
use super::{AccountId, AccountType, PortfolioState};
use domain::currency::{Currency, USD};
use domain::time::Date;

impl PortfolioState {
    /// The native fold and funding rules, staged across all accounts.
    pub fn try_fold_bound_accounts(
        &mut self,
        fold: super::AccountFold<'_>,
    ) -> Result<(), &'static str> {
        if !fold.income.is_finite() || fold.income < 0. {
            return Err("negative saved income needs an explicit funded withdrawal");
        }
        self.staged_transaction(|staged| staged.fold_accounts_staged(fold))
    }

    pub(super) fn staged_transaction<T>(
        &mut self,
        apply: impl FnOnce(&mut Self) -> Result<T, &'static str>,
    ) -> Result<T, &'static str> {
        self.validate_usd_cash()?;
        let mut staged = self.clone();
        let result = apply(&mut staged)?;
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
        self.staged_transaction(|staged| {
            let valuation = staged.accounting_valuation();
            let mut accounting = super::accounting_flow::FlowAccounting {
                at,
                valuation,
                journal: &mut staged.replacement_journal,
                books: &staged.proved,
                defer_purchases: false,
                cash_book: staged.usd_cash_book.as_mut(),
                cad_cash_book: staged.cad_cash_book.as_mut(),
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

    /// Whether each cash-flow operation is one validated transaction: with
    /// currency books, whose custody must agree with the accounts' balances
    /// after every operation.
    pub(super) fn bound_accounting(&self) -> bool {
        self.usd_cash_book.is_some() || self.cad_cash_book.is_some()
    }

    /// An account's Canadian cost in the runtime's real-CAD coordinate: with
    /// the proved books, the cost their records hold (where Canada pools, each
    /// owner's shares at their pool's average); otherwise its lots'.
    pub(crate) fn current_ca_cost(&self, id: AccountId) -> Result<f64, &'static str> {
        let held = self
            .accounts
            .get(&id)
            .ok_or("Canadian cost account is missing")?;
        let level = self.basis_price_level();
        let books = self.proved.with(|books| {
            books.level = level;
            books.realize.then(|| books.canadian_cost(id, held))
        });
        if let Some(cost) = books.flatten() {
            return Ok(cost);
        }
        Ok(held
            .lots_iter()
            .map(|lot| lot.quantity * lot.basis.ca_per_unit)
            .sum())
    }

    /// Refuse an operation the custody path does not connect: on a state
    /// opened from custody or keeping currency books.
    pub(super) fn require_unpooled(&self, operation: &str) {
        assert!(
            !self.bound_accounting() && !self.opened_from_custody(),
            "custody accounting is not yet connected to {operation}"
        );
    }

    /// Refuse an operation on an account whose currency cash is bound.
    pub(super) fn require_unpooled_account(&self, id: AccountId, operation: &str) {
        assert!(
            !self.has_bound_cash(id),
            "currency cash accounting is not connected to {operation}"
        );
    }

    /// Execute the shared reserve-funding plan as one custody/cash transaction.
    /// Only unrestricted USD accounts may establish this USD cash reserve.
    pub(crate) fn fund_bound_cash_buffer(
        &mut self,
        at: Date,
    ) -> Result<Vec<(AccountId, crate::realization::AccountWithdrawal)>, &'static str> {
        self.staged_transaction(|state| {
            let Some(buffer) = state.cash_buffer else {
                return Ok(vec![]);
            };
            if buffer.currency != domain::currency::CurrencyFacet::Usd {
                return Err("reserve funding requires a USD cash buffer");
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
                books: &state.proved,
                defer_purchases: false,
                cash_book: state.usd_cash_book.as_mut(),
                cad_cash_book: state.cad_cash_book.as_mut(),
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
}
