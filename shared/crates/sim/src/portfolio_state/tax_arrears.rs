//! Unpaid tax principal is a nominal contract. The payment seam and estate
//! valuation use real portfolio dollars; convert at the book's actual stage,
//! never at a future sampled price. Tax reassessment arithmetic lives in
//! tax-optimize; this ledger only cancels already-established principal.
//!
//! Like TaxObligation, this ledger is USD-denominated, including obligations
//! converted from CA assessments. Native-currency FX exposure is not modeled.
use crate::action::TaxObligation;
use rust_decimal::Decimal;

#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub(super) struct NominalTaxArrear {
    obligation: TaxObligation,
}

impl NominalTaxArrear {
    pub(super) fn valid_checkpoint(&self) -> bool {
        self.obligation.amount.amount() > Decimal::ZERO
    }
}

#[cfg(test)]
mod tests {}
