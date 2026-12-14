//! Explicit investment CAD bank custody in the shared accounting state.
//! This is not admission of household personal spending cash under IRC 988(e).
//! Values passed by account flows are CAD / the shared USD price level; tax
//! gains are USD / that same price level. Only custody and costs are nominal.
use super::{PortfolioState, RuntimeAccount, cash::CashGrowth, currency_cash};
use cashflow::{TaxFacet, accounting::AccountingValuation};
use domain::{
    AccountType,
    currency::{CAD, Currency, CurrencyFacet},
    id::{AccountId, MemberId},
};
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use tax::us::currency::Book;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Treatment {
    Section988Investment,
}

/// Source caller must establish investment-purpose Section 988 treatment for
/// every account. Personal, business and elected alternative treatments are
/// unsupported. Persist this choice so checkpoints cannot silently change it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct InvestmentCash {
    treatment: Treatment,
    book: Book,
}

impl InvestmentCash {
    pub fn section988_investment(book: Book) -> Self {
        Self {
            treatment: Treatment::Section988Investment,
            book,
        }
    }

    pub fn book(&self) -> &Book {
        &self.book
    }

    pub(super) fn inherit_owner_at_fmv(
        &mut self,
        from: MemberId,
        to: MemberId,
        valuation: AccountingValuation,
    ) -> Result<Vec<AccountId>, &'static str> {
        self.book
            .inherit_owner_at_fmv(from, to, valuation.cad_to_usd())
    }

    pub fn named_binding<'a>(
        &'a self,
        names: &'a tax::custody_identity::Names,
    ) -> Result<impl Serialize + 'a, &'static str> {
        Ok((self.treatment, self.book.named_binding(names)?))
    }

    pub(super) fn archive(&self) -> Archive {
        Archive {
            treatment: self.treatment,
            book: self.book.archive(),
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Archive {
    treatment: Treatment,
    book: tax::us::currency::Archive,
}
impl Archive {
    pub(super) fn restore(&self) -> Result<InvestmentCash, &'static str> {
        Ok(InvestmentCash {
            treatment: self.treatment,
            book: self.book.restore()?,
        })
    }
}

pub use tax::currency_exchange::Exchange;

impl PortfolioState {
    /// Exchange investment cash at this scenario's current market quote.
    /// The caller records the returned tax observation exactly once. The
    /// purchased currency takes the actual amount sold as its foreign basis.
    pub fn exchange_cash(
        &mut self,
        from: AccountId,
        to: AccountId,
        sale: Exchange,
        id: &str,
        at: domain::time::Date,
    ) -> Result<cashflow::CashflowEvent, &'static str> {
        let rate = self.cad_to_usd().ok_or("exchange needs a scenario quote")?;
        if rate.observed_at().date() > at || rate.rate() <= Decimal::ZERO {
            return Err("exchange needs a positive quote available by the trade date");
        }
        let quote = rate.rate();
        self.staged_transaction(|s| {
            let valuation = s.accounting_valuation();
            let (cad, usd) = match sale {
                Exchange::SellCad(_) => (from, to),
                Exchange::SellUsd(_) => (to, from),
            };
            let cad_book = &mut s.cad_cash_book.as_mut().ok_or("CAD book missing")?.book;
            let usd_book = s.usd_cash_book.as_mut().ok_or("USD book missing")?;
            let event = sale
                .settle(from, to, cad_book, usd_book, quote)?
                .tax_observation(id.into(), at);
            let cad_balance =
                currency_cash::real(cad_book.custody(cad)?.units.amount(), valuation)?;
            let usd_balance =
                currency_cash::real_exact(&usd_book.custody(usd)?.units.amount(), valuation)?;
            s.accounts
                .get_mut(&cad)
                .ok_or("CAD account missing")?
                .bond
                .set_value(cad_balance);
            s.accounts
                .get_mut(&usd)
                .ok_or("USD account missing")?
                .bond
                .set_value(usd_balance);
            s.recompute_aggregate_cache();
            Ok(event)
        })
    }

    /// Admit both currency books atomically: no interval of unbound CAD cash
    /// while a USD-only completeness check has already succeeded. Ownership,
    /// historical costs and tax scope must come from the source adapter.
    pub fn install_currency_cash_books(
        &mut self,
        usd: Option<tax::ca::currency::usd_cash::Book>,
        cad: Option<InvestmentCash>,
        owners: &BTreeMap<AccountId, MemberId>,
    ) -> Result<(), &'static str> {
        if self.usd_cash_book.is_some() || self.cad_cash_book.is_some() {
            return Err("currency cash needs fresh cash books");
        }
        if usd.is_none() && cad.is_none() {
            return Err("currency cash books are missing");
        }
        if self.cash_buffer.is_some() || self.accounts.values().any(|a| a.overlay_managed) {
            return Err("currency cash cannot share an unbound overlay or buffer");
        }
        for (id, owner) in usd
            .iter()
            .flat_map(|b| b.accounts().map(|(id, c)| (id, c.owner)))
            .chain(
                cad.iter()
                    .flat_map(|c| c.book.accounts().map(|(id, c)| (id, c.owner))),
            )
        {
            if owners.get(&id) != Some(&owner) {
                return Err("currency cash owner differs from source account structure");
            }
        }
        let mut staged = self.clone();
        staged.usd_cash_book = usd;
        staged.cad_cash_book = cad;
        staged.validate_currency_cash()?;
        *self = staged;
        Ok(())
    }

    pub fn cad_cash_book(&self) -> Option<&InvestmentCash> {
        self.cad_cash_book.as_ref()
    }

    pub(super) fn validate_currency_cash(&self) -> Result<(), &'static str> {
        if self.usd_cash_book.is_none() && self.cad_cash_book.is_none() {
            return Ok(());
        }
        if self.cash_buffer.is_some_and(|b| {
            b.currency != CurrencyFacet::Usd
                || !b.target.is_finite()
                || b.target <= 0.
                || self
                    .usd_cash_book
                    .as_ref()
                    .is_none_or(|book| book.custody(b.account_id).is_err())
        }) || self.accounts.iter().any(|(id, a)| {
            a.overlay_managed || (a.account_type == AccountType::Cash && !self.has_bound_cash(*id))
        }) {
            return Err("runtime cash acquired an unbound account or overlay");
        }
        if let Some(book) = &self.usd_cash_book {
            for (id, _) in book.accounts() {
                currency_cash::validate(
                    id,
                    self.accounts
                        .get(&id)
                        .ok_or("USD cash account is missing")?,
                    book,
                    self.accounting_valuation(),
                )?;
            }
        }
        if let Some(cash) = &self.cad_cash_book {
            for (id, _) in cash.book.accounts() {
                validate(
                    id,
                    self.accounts
                        .get(&id)
                        .ok_or("CAD cash account is missing")?,
                    cash,
                    self.accounting_valuation(),
                )?;
            }
        }
        Ok(())
    }
}

fn validate(
    id: AccountId,
    account: &RuntimeAccount,
    cash: &InvestmentCash,
    valuation: AccountingValuation,
) -> Result<(), &'static str> {
    if account.account_type != AccountType::Cash
        || account.currency != CurrencyFacet::Cad
        || account.cash_growth != CashGrowth::ConstantNominal
        || account.overlay_managed
        || account.purchase_policy.is_some()
        || account.equity.value() != 0.
        || account.lots_iter().any(|lot| lot.quantity != 0.)
    {
        return Err("CAD cash requires nominal, lot-free CAD custody");
    }
    let expected = currency_cash::real(cash.book.custody(id)?.units.amount(), valuation)?;
    if !account.balance().is_finite()
        || (expected - account.balance()).abs() > expected.abs().max(1.) * 1e-12
    {
        return Err("CAD cash ledger differs from runtime balance");
    }
    Ok(())
}

pub(super) fn credit(
    id: AccountId,
    account: &mut RuntimeAccount,
    amount: f64,
    cash: &mut InvestmentCash,
    valuation: AccountingValuation,
) -> Result<(), &'static str> {
    validate(id, account, cash, valuation)?;
    if !amount.is_finite() || amount < 0. {
        return Err("invalid CAD cash credit");
    }
    if amount == 0. {
        return Ok(());
    }
    let units =
        currency_cash::flow_units(Currency::<CAD>::from_f64_retain(amount).amount(), valuation)?;
    let cost = units
        .checked_mul(valuation.cad_to_usd())
        .ok_or("CAD cash cost overflow")?;
    let mut staged = cash.clone();
    staged
        .book
        .acquire(id, Currency::new(units), Currency::new(cost))?;
    let balance = currency_cash::real(staged.book.custody(id)?.units.amount(), valuation)?;
    account.bond.set_value(balance);
    *cash = staged;
    Ok(())
}

pub(super) fn withdraw(
    id: AccountId,
    account: &mut RuntimeAccount,
    amount: Currency<CAD>,
    cash: &mut InvestmentCash,
    valuation: AccountingValuation,
) -> Result<crate::realization::AccountWithdrawal, &'static str> {
    validate(id, account, cash, valuation)?;
    if amount.amount() < Decimal::ZERO {
        return Err("negative CAD cash withdrawal");
    }
    let units = currency_cash::debit_units(
        amount,
        account.balance(),
        cash.book.custody(id)?.units.amount(),
        valuation,
    )?;
    let native_amount = currency_cash::real(units, valuation)?;
    let mut receipt = crate::realization::AccountWithdrawal {
        valuation,
        account_type: AccountType::Cash,
        amount: native_amount,
        equity_debit: 0.,
        bond_debit: native_amount,
        equity: Default::default(),
        bond: Default::default(),
        charitable_fmv: 0.,
        gifts: vec![],
    };
    if units == Decimal::ZERO {
        return Ok(receipt);
    }
    let proceeds = units
        .checked_mul(valuation.cad_to_usd())
        .ok_or("CAD cash proceeds overflow")?;
    let mut staged = cash.clone();
    let disposed = staged
        .book
        .dispose(id, Currency::new(units), Currency::new(proceeds))?;
    let gain = currency_cash::real(disposed.gain.amount(), valuation)?;
    let balance = currency_cash::real(staged.book.custody(id)?.units.amount(), valuation)?;
    if gain != 0. {
        receipt.bond.income.push(crate::realization::IncomeLine {
            facet: TaxFacet::CurrencyInvestmentGainUS,
            amount: gain,
        });
    }
    account.bond.set_value(balance);
    *cash = staged;
    Ok(receipt)
}

#[cfg(test)]
mod tests;
