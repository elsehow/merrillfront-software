//! Explicit investment CAD bank custody in the shared accounting state.
//! This is not admission of household personal spending cash under IRC 988(e).
//! Values passed by account flows are CAD / the shared USD price level; tax
//! gains are USD / that same price level. Only custody and costs are nominal.
use super::{PortfolioState, RuntimeAccount, cash::CashGrowth, currency_cash};
use cashflow::accounting::AccountingValuation;
use domain::{
    AccountType,
    currency::CurrencyFacet,
    id::{AccountId, MemberId},
};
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

    pub(crate) fn named_binding<'a>(
        &'a self,
        names: &'a tax::custody_identity::Names,
    ) -> Result<impl Serialize + 'a, &'static str> {
        Ok((self.treatment, self.book.named_binding(names)?))
    }
}

impl PortfolioState {
    /// Admit both currency books atomically: no interval of unbound CAD cash
    /// while a USD-only completeness check has already succeeded. Ownership,
    /// historical costs and tax scope must come from the source adapter.
    pub(crate) fn install_currency_cash_books(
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
        if self.cash_buffer.is_some() {
            return Err("currency cash cannot share a cash buffer");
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
        }) || self
            .accounts
            .iter()
            .any(|(id, a)| a.account_type == AccountType::Cash && !self.has_bound_cash(*id))
        {
            return Err("runtime cash acquired an unbound account");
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
