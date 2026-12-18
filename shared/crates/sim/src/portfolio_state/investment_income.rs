//! Distribution accounting for a real-return bond sleeve. The market supplies
//! cash income separately from total return: price appreciation is never
//! inferred to be interest. Values and receipts are in the simulation's real
//! numeraire; nominal acquisition basis is re-expressed at each growth step.
//!
//! This supports ordinary cash distributions, not TIPS principal accretion.
//! Inflation-indexed debt needs its own OID/deflation ledger and cannot opt in
//! merely by providing its total return as a distribution yield.
use super::PortfolioState;
use crate::foreign_dividend::AccountDividendTax;
use domain::id::AccountId;

#[derive(Debug, Clone, Copy, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct InvestmentIncomeReceipt {
    pub account: AccountId,
    pub gross_usd: f64,
    /// Current taxable cash must have a character; sheltered reinvestments
    /// make no claim about qualified dividends or capital distributions.
    pub kind: Option<crate::account_market::IncomeKind>,
    pub tax: AccountDividendTax,
    /// Source-state prices, retained even if a later operation advances the book.
    pub valuation: cashflow::accounting::AccountingValuation,
}

impl PortfolioState {
    /// Change units, not nominal cost: a $100 nominal basis at P=1.1 is
    /// $90.91 in today's purchasing-power units. Apply before growth, after
    /// opening cash settlement, so freshly acquired lots share the convention.
    /// No value, quantity, owner, access rule or acquisition date changes.
    pub(super) fn reexpress_basis(&mut self, inflation: f64) {
        let factor = 1. + inflation;
        assert!(
            factor.is_finite() && factor > 0.,
            "invalid price-level change"
        );
        self.basis_price_level.advance(inflation);
        for account in self.accounts.values_mut() {
            for lot in account.equity.lots.iter_mut().chain(&mut account.bond.lots) {
                lot.basis.us_per_unit /= factor;
                lot.basis.ca_per_unit /= factor;
                if let Some(history) = &mut lot.fund_history {
                    history.capital_per_unit /= factor;
                }
            }
        }
        self.replacement_journal.reexpress(factor);
    }

    /// Price level at which the current nominal acquisition basis is expressed
    /// in real units. Opening and pre-growth realizations use this state, not
    /// the future end-of-month level already emitted by the market sampler.
    pub fn basis_price_level(&self) -> f64 {
        self.basis_price_level.value()
    }

    /// Valuation of this accounting state, not the market sampler's future row.
    pub fn accounting_valuation(&self) -> cashflow::accounting::AccountingValuation {
        cashflow::accounting::AccountingValuation::new(
            rust_decimal::Decimal::from_f64_retain(self.basis_price_level()).unwrap(),
            rust_decimal::Decimal::from_f64_retain(self.tax_cad_to_usd()).unwrap(),
        )
        .expect("portfolio accounting prices must be positive")
    }
}

#[cfg(test)]
mod tests {}
