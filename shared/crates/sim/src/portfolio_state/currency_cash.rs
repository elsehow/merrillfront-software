//! Exact nominal currency custody attached to each native path. Portfolio
//! purchasing-power values are a view of that custody, not its tax cost.
use super::{PortfolioState, RuntimeAccount, cash::CashGrowth};
use cashflow::accounting::AccountingValuation;
use domain::{AccountType, currency::CurrencyFacet, id::AccountId};
use rust_decimal::{Decimal, prelude::ToPrimitive};
use tax::ca::currency::usd_cash::Book;
use tax::quantity::ExactUnits;

impl PortfolioState {
    pub(crate) fn install_bound_cash_reserve(
        &mut self,
        account: AccountId,
        target_real_usd: f64,
        coverage: super::CashReserveCoverage,
    ) -> Result<(), &'static str> {
        self.validate_usd_cash()?;
        if self.cash_buffer.is_some()
            || self
                .usd_cash_book
                .as_ref()
                .is_none_or(|b| b.custody(account).is_err())
            || !target_real_usd.is_finite()
            || target_real_usd <= 0.
        {
            return Err("native reserve needs fresh bound USD custody and a positive real target");
        }
        self.cash_buffer = Some(super::CashBufferState {
            account_id: account,
            target: target_real_usd,
            currency: CurrencyFacet::Usd,
            coverage,
        });
        Ok(())
    }

    pub fn usd_cash_book(&self) -> Option<&Book> {
        self.usd_cash_book.as_ref()
    }

    pub(super) fn validate_usd_cash(&self) -> Result<(), &'static str> {
        self.validate_currency_cash()
    }

    pub(super) fn has_bound_cash(&self, id: AccountId) -> bool {
        self.usd_cash_book
            .as_ref()
            .is_some_and(|book| book.custody(id).is_ok())
            || self
                .cad_cash_book
                .as_ref()
                .is_some_and(|cash| cash.book().custody(id).is_ok())
    }
}

pub(super) fn validate(
    id: AccountId,
    account: &RuntimeAccount,
    book: &Book,
    valuation: AccountingValuation,
) -> Result<(), &'static str> {
    if account.account_type != AccountType::Cash
        || account.currency != CurrencyFacet::Usd
        || account.cash_growth != CashGrowth::ConstantNominal
        || account.purchase_policy.is_some()
        || account.equity.value() != 0.
        || account.lots_iter().any(|lot| lot.quantity != 0.)
    {
        return Err("USD cash requires nominal, lot-free USD cash custody");
    }
    let expected = real_exact(&book.custody(id)?.units.amount(), valuation)?;
    if !account.balance().is_finite()
        || (expected - account.balance()).abs() > expected.abs().max(1.) * 1e-12
    {
        return Err("USD cash ledger differs from runtime balance");
    }
    Ok(())
}

pub(super) fn real(nominal: Decimal, valuation: AccountingValuation) -> Result<f64, &'static str> {
    nominal
        .checked_div(valuation.usd_price_level())
        .and_then(|v| v.to_f64())
        .filter(|v| v.is_finite())
        .ok_or("cash value is unrepresentable")
}

pub(super) fn real_exact(
    nominal: &ExactUnits,
    valuation: AccountingValuation,
) -> Result<f64, &'static str> {
    nominal
        .ratio_money(&ExactUnits::from_decimal(valuation.usd_price_level()))
        .and_then(|v| v.to_f64())
        .filter(|v| v.is_finite())
        .ok_or("cash value is unrepresentable")
}
