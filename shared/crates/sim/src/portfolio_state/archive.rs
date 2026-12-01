//! Complete portfolio state at an already executed native boundary. This is
//! one component of a household checkpoint: the event log, tax rewriter, policy
//! and sampler must be bound and restored alongside it. Restoration never
//! re-seeds holdings, re-prices receipts, grants account access or emits income.
use super::*;
use crate::opening_sales::history::AcquisitionHistory;

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Archive {
    schema_version: u32,
    balance: f64,
    stock_fraction: f32,
    accounts: Vec<(AccountId, RuntimeAccount)>,
    cad_to_usd: Option<ExchangeRate<CAD, USD>>,
    tax_fx_pinned: bool,
    investment_income: Vec<investment_income::InvestmentIncomeReceipt>,
    independent_market_accounts: std::collections::BTreeSet<AccountId>,
    basis_price_level: f64,
    sleeve_priority: SleevePriority,
    unapplied_attribution: f64,
    consumption_withdrawals: Option<Vec<(AccountId, crate::realization::AccountWithdrawal)>>,
    charitable_inkind_remaining: f64,
    consumption_refund: Option<(AccountId, f64, f64)>,
    cash_buffer: Option<CashBufferState>,
    replacement_journal: wash_sale::archive::Archive,
    pooled_book: Option<tax::ca::acb_book::audit::archive::Archive>,
    usd_cash_book: Option<tax::ca::currency::usd_cash::archive::Archive>,
    #[serde(default)]
    cad_cash_book: Option<cad_cash::Archive>,
    pooled_purchase_properties: std::sync::Arc<purchases::PurchaseProperties>,
    housing: Option<HousingPosition>,
    housing_receipt: Option<crate::housing_accounting::HousingReceipt>,
    housing_book: Option<crate::housing_accounting::archive::Archive>,
    funding_policy: funding::FundingPolicy,
    tax_arrears: Vec<tax_arrears::NominalTaxArrear>,
}

impl PortfolioState {
    pub fn archive(&self) -> Result<Archive, &'static str> {
        let saved = Archive {
            schema_version: 1,
            balance: self.balance,
            stock_fraction: self.stock_fraction,
            accounts: self
                .accounts
                .iter()
                .map(|(id, a)| (*id, a.clone()))
                .collect(),
            cad_to_usd: self.cad_to_usd,
            tax_fx_pinned: self.tax_fx_pinned,
            investment_income: self.investment_income.clone(),
            independent_market_accounts: self.independent_market_accounts.clone(),
            basis_price_level: self.basis_price_level.value(),
            sleeve_priority: self.sleeve_priority,
            unapplied_attribution: self.unapplied_attribution,
            consumption_withdrawals: self.consumption_withdrawals.clone(),
            charitable_inkind_remaining: self.charitable_inkind_remaining,
            consumption_refund: self.consumption_refund,
            cash_buffer: self.cash_buffer,
            replacement_journal: self
                .replacement_journal
                .archive(self.pooled_book.as_ref())?,
            pooled_book: self.pooled_book.as_ref().map(|b| b.archive()),
            usd_cash_book: self.usd_cash_book.as_ref().map(|b| b.archive()),
            cad_cash_book: self.cad_cash_book.as_ref().map(|b| b.archive()),
            pooled_purchase_properties: self.pooled_purchase_properties.clone(),
            housing: self.housing,
            housing_receipt: self.housing_receipt.clone(),
            housing_book: self.housing_book.as_ref().map(|b| b.archive()),
            funding_policy: self.funding_policy.clone(),
            tax_arrears: self.tax_arrears.clone(),
        };
        if saved.restore(self.original_acquisition_history())? != *self {
            return Err("portfolio archive differs from executed state");
        }
        Ok(saved)
    }
}

#[cfg(test)]
mod tests;

impl Archive {
    /// Rebind the original admitted report evidence; current holdings cannot
    /// stand in for acquisition history. This does not authenticate the archive
    /// or enable a later-date household refresh on its own.
    pub fn restore(
        &self,
        history: Option<&AcquisitionHistory>,
    ) -> Result<PortfolioState, &'static str> {
        if self.schema_version != 1 {
            return Err("unsupported portfolio archive version");
        }
        let accounts: BTreeMap<_, _> = self.accounts.iter().cloned().collect();
        if accounts.len() != self.accounts.len() {
            return Err("duplicate archived account");
        }
        let pooled_book = self.pooled_book.as_ref().map(|b| b.restore()).transpose()?;
        if let Some(book) = &pooled_book {
            super::pooled::validate_continuation(book)?;
        }
        let replacement_journal =
            self.replacement_journal
                .restore(pooled_book.as_ref(), history, &accounts)?;
        let state = PortfolioState {
            balance: self.balance,
            stock_fraction: self.stock_fraction,
            accounts,
            cad_to_usd: self.cad_to_usd,
            tax_fx_pinned: self.tax_fx_pinned,
            investment_income: self.investment_income.clone(),
            independent_market_accounts: self.independent_market_accounts.clone(),
            basis_price_level: crate::inflation::AccountingPriceLevel::from_checkpoint(
                self.basis_price_level,
            )?,
            sleeve_priority: self.sleeve_priority,
            unapplied_attribution: self.unapplied_attribution,
            consumption_withdrawals: self.consumption_withdrawals.clone(),
            charitable_inkind_remaining: self.charitable_inkind_remaining,
            consumption_refund: self.consumption_refund,
            cash_buffer: self.cash_buffer,
            replacement_journal,
            pooled_book,
            cad_cash_book: self
                .cad_cash_book
                .as_ref()
                .map(|b| b.restore())
                .transpose()?,
            usd_cash_book: self
                .usd_cash_book
                .as_ref()
                .map(|b| b.restore())
                .transpose()?,
            pooled_purchase_properties: self.pooled_purchase_properties.clone(),
            housing: self.housing,
            housing_receipt: self.housing_receipt.clone(),
            housing_book: self
                .housing_book
                .as_ref()
                .map(|b| b.restore())
                .transpose()?,
            funding_policy: self.funding_policy.clone(),
            tax_arrears: self.tax_arrears.clone(),
        };
        validate(&state)?;
        Ok(state)
    }
}

fn validate(state: &PortfolioState) -> Result<(), &'static str> {
    if !state.balance.is_finite()
        || state.balance < 0.
        || !state.stock_fraction.is_finite()
        || !(0.0..=1.0).contains(&state.stock_fraction)
        || state
            .cad_to_usd
            .is_some_and(|fx| fx.rate() <= rust_decimal::Decimal::ZERO)
        || !state.unapplied_attribution.is_finite()
        || !state.charitable_inkind_remaining.is_finite()
    {
        return Err("invalid archived portfolio valuation");
    }
    for (id, account) in &state.accounts {
        let mut lots = std::collections::BTreeSet::new();
        for sleeve in [&account.equity, &account.bond] {
            if !sleeve.value().is_finite()
                || sleeve.value() < 0.
                || sleeve
                    .unheld_quotes
                    .values()
                    .any(|p| !p.is_finite() || *p < 0.)
            {
                return Err("invalid archived sleeve valuation");
            }
            for lot in &sleeve.lots {
                if !lots.insert(lot.id)
                    || !lot.quantity.is_finite()
                    || lot.quantity < 0.
                    || !lot.price_weight.is_finite()
                    || lot.price_weight <= 0.
                    || !lot.basis.us_per_unit.is_finite()
                    || !lot.basis.ca_per_unit.is_finite()
                    || lot.fund_history.as_ref().is_some_and(|h| !h.valid())
                {
                    return Err("invalid archived runtime lot");
                }
            }
        }
        if let Some(book) = &state.pooled_book
            && (matches!(
                account.account_type,
                AccountType::Taxable | AccountType::CaNonRegistered
            ) || book.custody_owner(*id).is_ok())
        {
            crate::realization::pooled::validate_custody_account(*id, account, book)?;
            crate::realization::pooled::validate_result(*id, account, account, book)?;
        }
    }
    if let Some(book) = &state.pooled_book {
        for (id, _) in book.tax_accounts().chain(book.observed_accounts()) {
            if !state.accounts.contains_key(&id) {
                return Err("archived bound custody lacks its runtime account");
            }
        }
    }
    if state.pooled_book.is_none()
        && (state.usd_cash_book.is_some() || state.cad_cash_book.is_some())
    {
        return Err("archived currency custody lacks its shared security accounting");
    }
    state.validate_usd_cash()?;
    if state
        .tax_arrears
        .iter()
        .any(|debt| !debt.valid_checkpoint())
    {
        return Err("invalid archived tax obligation");
    }
    if state.cash_buffer.is_some_and(|b| {
        !b.target.is_finite()
            || b.target < 0.
            || !state.accounts.contains_key(&b.account_id)
            || (b.coverage == CashReserveCoverage::EligibleHouseholdCash
                && (b.currency != CurrencyFacet::Usd
                    || state
                        .usd_cash_book
                        .as_ref()
                        .is_none_or(|book| book.custody(b.account_id).is_err())))
    }) {
        return Err("invalid archived cash buffer");
    }
    if state.housing.is_some_and(|h| {
        !h.home_value_cad.is_finite()
            || h.home_value_cad < 0.
            || !h.mortgage_balance_cad.is_finite()
            || h.mortgage_balance_cad < 0.
    }) {
        return Err("invalid archived housing position");
    }
    Ok(())
}
