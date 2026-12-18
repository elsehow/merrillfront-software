//! Exact nominal currency custody attached to each native path. Portfolio
//! purchasing-power values are a view of that custody, not its tax cost.
use super::{PortfolioState, RuntimeAccount, cash::CashGrowth};
use cashflow::accounting::AccountingValuation;
use domain::{
    AccountType,
    currency::{Currency, CurrencyFacet, USD},
    id::AccountId,
};
use rust_decimal::{Decimal, prelude::ToPrimitive};
use tax::ca::currency::usd_cash::Book;
use tax::quantity::{ExactCurrency, ExactUnits};

impl PortfolioState {
    pub fn install_bound_cash_reserve(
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

    pub(crate) fn cash_reserve_accounts(&self) -> std::collections::BTreeSet<AccountId> {
        let Some(buffer) = self.cash_buffer else {
            return Default::default();
        };
        match buffer.coverage {
            super::CashReserveCoverage::DesignatedAccount => [buffer.account_id].into(),
            super::CashReserveCoverage::EligibleHouseholdCash => self
                .accounts
                .keys()
                .copied()
                .filter(|id| self.has_bound_cash(*id) && self.can_fund(id))
                .collect(),
        }
    }

    pub fn usd_cash_book(&self) -> Option<&Book> {
        self.usd_cash_book.as_ref()
    }

    pub(super) fn validate_usd_cash(&self) -> Result<(), &'static str> {
        self.validate_currency_cash()
    }

    pub(super) fn require_unbound_currency_cash(&self, operation: &str) {
        assert!(
            self.usd_cash_book.is_none() && self.cad_cash_book.is_none(),
            "currency cash accounting is not connected to {operation}"
        );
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
        || account.overlay_managed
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

pub(super) fn credit(
    id: AccountId,
    account: &mut RuntimeAccount,
    amount: f64,
    book: &mut Book,
    valuation: AccountingValuation,
) -> Result<(), &'static str> {
    validate(id, account, book, valuation)?;
    if !amount.is_finite() || amount < 0. {
        return Err("invalid USD cash credit");
    }
    if amount == 0. {
        return Ok(());
    }
    let units = flow_units(Currency::<USD>::from_f64_retain(amount).amount(), valuation)?;
    let cost = units
        .checked_div(valuation.cad_to_usd())
        .ok_or("USD cash cost overflow")?;
    let mut staged = book.clone();
    staged.acquire(id, Currency::new(units), Currency::new(cost))?;
    let balance = real_exact(&staged.custody(id)?.units.amount(), valuation)?;
    account.bond.set_value(balance);
    *book = staged;
    Ok(())
}

pub(super) fn withdraw(
    id: AccountId,
    account: &mut RuntimeAccount,
    amount: Currency<USD>,
    book: &mut Book,
    valuation: AccountingValuation,
) -> Result<crate::realization::AccountWithdrawal, &'static str> {
    validate(id, account, book, valuation)?;
    if amount.amount() < Decimal::ZERO {
        return Err("negative USD cash withdrawal");
    }
    let held = book.custody(id)?;
    let units = exact_debit_units(amount, account.balance(), held.units.amount(), valuation)?;
    let mut receipt = crate::realization::AccountWithdrawal {
        valuation,
        account_type: AccountType::Cash,
        amount: real_exact(&units, valuation)?,
        equity_debit: 0.,
        bond_debit: real_exact(&units, valuation)?,
        equity: Default::default(),
        bond: Default::default(),
        charitable_fmv: 0.,
        gifts: vec![],
    };
    if units == Decimal::ZERO {
        return Ok(receipt);
    }
    let proceeds = units
        .ratio_money(&ExactUnits::from_decimal(valuation.cad_to_usd()))
        .ok_or("USD cash proceeds overflow")?;
    let mut staged = book.clone();
    let disposed = staged.dispose_exact(id, ExactCurrency::new(units), Currency::new(proceeds))?;
    let gain = real(disposed.gain.amount(), valuation)?;
    let balance = real_exact(&staged.custody(id)?.units.amount(), valuation)?;
    if gain != 0. {
        receipt.bond.income.push(crate::realization::IncomeLine {
            facet: cashflow::TaxFacet::CurrencyCapitalGainCA,
            amount: gain,
        });
    }
    account.bond.set_value(balance);
    *book = staged;
    Ok(receipt)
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

pub(super) fn debit_units<C: domain::currency::CurrencyTag>(
    amount: Currency<C>,
    balance: f64,
    held: Decimal,
    valuation: AccountingValuation,
) -> Result<Decimal, &'static str> {
    exact_debit_units(amount, balance, ExactUnits::from_decimal(held), valuation)?
        .to_decimal()
        .ok_or("cash debit requires exact aggregate custody")
}

fn exact_debit_units<C: domain::currency::CurrencyTag>(
    amount: Currency<C>,
    balance: f64,
    held: ExactUnits,
    valuation: AccountingValuation,
) -> Result<ExactUnits, &'static str> {
    // Full-account decisions move every nominal unit, including precision
    // beyond a Decimal. Partial tax payments retain their Decimal boundary.
    if amount.amount() >= Currency::<USD>::from_f64_retain(balance).amount() {
        return Ok(held);
    }
    let nominal = amount
        .amount()
        .checked_mul(valuation.usd_price_level())
        .ok_or("cash debit overflow")?;
    let nominal = ExactUnits::from_decimal(nominal);
    let modeled = ExactUnits::from_decimal(flow_units(amount.amount(), valuation)?);
    Ok(if nominal < held && modeled >= held {
        nominal
    } else {
        modeled.min(held)
    })
}

/// Modeled flows originate in the simulator's f64 monetary arithmetic. Use
/// its existing Currency::from_f64 emission boundary after re-expressing them
/// in nominal USD, rather than fabricating 28 significant source digits by
/// multiplying two retained binary mantissas. Opening custody is never rounded.
pub(super) fn flow_units(
    real: Decimal,
    valuation: AccountingValuation,
) -> Result<Decimal, &'static str> {
    let nominal = real
        .checked_mul(valuation.usd_price_level())
        .and_then(|v| v.to_f64())
        .filter(|v| v.is_finite())
        .ok_or("cash flow overflow")?;
    let units = Currency::<USD>::from_f64(nominal).amount();
    if nominal > 0. && units <= Decimal::ZERO {
        return Err("cash flow is unrepresentable");
    }
    Ok(units)
}
