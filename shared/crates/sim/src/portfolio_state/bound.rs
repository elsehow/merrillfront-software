//! Cash-flow operations as one validated transaction: a state keeping
//! currency books must agree with its accounts' balances after each one, so
//! each is staged on a copy and kept only if it succeeds.
use super::{AccountId, PortfolioState};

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

    /// Whether each cash-flow operation is one validated transaction: with
    /// currency books, whose custody must agree with the accounts' balances
    /// after every operation.
    pub(super) fn bound_accounting(&self) -> bool {
        self.usd_cash_book.is_some() || self.cad_cash_book.is_some()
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
}
