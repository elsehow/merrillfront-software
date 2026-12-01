//! Unpaid tax principal is a nominal contract. The payment seam and estate
//! valuation use real portfolio dollars; convert at the book's actual stage,
//! never at a future sampled price. Tax reassessment arithmetic lives in
//! tax-optimize; this ledger only cancels already-established principal.
//!
//! Like TaxObligation, this ledger is USD-denominated, including obligations
//! converted from CA assessments. Native-currency FX exposure is not modeled.
use super::PortfolioState;
use crate::action::TaxObligation;
use domain::currency::{Currency, USD};
use rust_decimal::Decimal;

#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub(super) struct NominalTaxArrear {
    obligation: TaxObligation,
}

fn price(value: f64) -> Decimal {
    Decimal::from_f64_retain(value)
        .filter(|p| *p > Decimal::ZERO)
        .expect("tax payment requires a positive representable price level")
}

impl NominalTaxArrear {
    pub(super) fn valid_checkpoint(&self) -> bool {
        self.obligation.amount.amount() > Decimal::ZERO
    }
    pub(super) fn real_amount(&self, level: f64) -> Currency<USD> {
        Currency::new(self.obligation.amount.amount() / price(level))
    }
}

impl PortfolioState {
    pub fn unpaid_nominal_tax_for_year(&self, year: cashflow::TaxYear) -> Currency<USD> {
        Currency::new(
            self.tax_arrears
                .iter()
                .filter(|a| a.obligation.year == year)
                .map(|a| a.obligation.amount.amount())
                .sum(),
        )
    }
    /// Reduce this year's combined USD tax contract before refunding cash.
    /// Returns the excess reduction after all matching arrears are cancelled.
    /// This does not net a different year's debt or assert government-specific
    /// overpayments; withholding/refunds use the existing combined contract.
    pub(crate) fn reduce_unpaid_nominal_tax(
        &mut self,
        year: cashflow::TaxYear,
        reduction: Currency<USD>,
    ) -> Currency<USD> {
        assert!(reduction.amount() >= Decimal::ZERO);
        let due = self.unpaid_nominal_tax_for_year(year).amount();
        if due == Decimal::ZERO {
            return reduction;
        }
        let cancelled = reduction.amount().min(due);
        let mut remaining = cancelled;
        let last = self
            .tax_arrears
            .iter()
            .rposition(|a| a.obligation.year == year)
            .unwrap();
        for (index, arrear) in self.tax_arrears.iter_mut().enumerate() {
            if arrear.obligation.year != year {
                continue;
            }
            let amount = arrear.obligation.amount.amount();
            let cancel = if index == last {
                remaining
            } else {
                (amount * cancelled / due).min(remaining)
            }
            .min(amount);
            arrear.obligation.amount = Currency::new(amount - cancel);
            remaining -= cancel;
            if remaining == Decimal::ZERO {
                break;
            }
        }
        self.tax_arrears
            .retain(|a| a.obligation.amount.amount() > Decimal::ZERO);
        assert_eq!(remaining, Decimal::ZERO, "tax reduction was not conserved");
        Currency::new(reduction.amount() - cancelled)
    }
    /// Capture an unpaid real amount at this payment stage's price level.
    pub(crate) fn carry_unpaid_tax(&mut self, mut obligation: TaxObligation) {
        assert!(obligation.amount.amount() > Decimal::ZERO);
        obligation.amount =
            Currency::new(obligation.amount.amount() * price(self.basis_price_level()));
        self.tax_arrears.push(NominalTaxArrear { obligation });
    }

    /// Payment proposals are in the same real units as the available accounts.
    /// The caller pays them once and returns only any still-unfunded balance.
    pub(crate) fn take_unpaid_tax_for_payment(&mut self) -> Vec<TaxObligation> {
        let level = self.basis_price_level();
        std::mem::take(&mut self.tax_arrears)
            .into_iter()
            .map(|p| TaxObligation {
                amount: p.real_amount(level),
                ..p.obligation
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use cashflow::{TaxJurisdiction, TaxYear};
    use std::collections::BTreeMap;

    #[test]
    fn reassessment_cancels_only_its_years_nominal_debt_before_any_cash_refund() {
        let mut book = PortfolioState::new(0., 0.);
        book.grow_with_nominal_contracts(0., 0., 0.25, &BTreeMap::new());
        for (year, jurisdiction, real_due) in [
            (2026, TaxJurisdiction::Us, 40),
            (2026, TaxJurisdiction::Ca, 60),
            (2027, TaxJurisdiction::Us, 80),
        ] {
            book.carry_unpaid_tax(TaxObligation {
                year: TaxYear(year),
                jurisdiction,
                amount: Currency::new(Decimal::from(real_due)),
            });
        }
        assert_eq!(
            book.unpaid_nominal_tax_for_year(TaxYear(2026)).amount(),
            Decimal::from(125)
        );
        assert_eq!(
            book.reduce_unpaid_nominal_tax(TaxYear(2026), Currency::new(Decimal::from(25)))
                .amount(),
            Decimal::ZERO
        );
        assert_eq!(
            book.unpaid_nominal_tax_for_year(TaxYear(2026)).amount(),
            Decimal::from(100)
        );
        assert_eq!(
            book.unpaid_nominal_tax_for_year(TaxYear(2027)).amount(),
            Decimal::from(100)
        );
        // Cancellation is proportional within the existing combined contract.
        assert_eq!(
            book.tax_arrears[0].obligation.amount.amount(),
            Decimal::from(40)
        );
        assert_eq!(
            book.tax_arrears[1].obligation.amount.amount(),
            Decimal::from(60)
        );
        book.grow_with_nominal_contracts(0., 0., -0.2, &BTreeMap::new());
        let refund =
            book.reduce_unpaid_nominal_tax(TaxYear(2026), Currency::new(Decimal::from(115)));
        assert_eq!(refund.amount(), Decimal::from(15));
        assert_eq!(
            book.unpaid_nominal_tax_for_year(TaxYear(2026)).amount(),
            Decimal::ZERO
        );
        assert_eq!(book.unpaid_tax_usd(), 100.);
        assert_eq!(book.total_balance(), 0.); // Caller must actually credit refund.
    }

    #[test]
    fn debt_created_after_inflation_is_valued_at_its_own_payment_stage() {
        let mut book = PortfolioState::new(0., 0.);
        book.grow_with_nominal_contracts(0., 0., 0.25, &BTreeMap::new());
        book.carry_unpaid_tax(TaxObligation {
            jurisdiction: TaxJurisdiction::Us,
            year: TaxYear(2027),
            amount: Currency::from_f64(80.),
        });
        assert_eq!(book.unpaid_tax_usd(), 80.);
        book.grow_with_nominal_contracts(0., 0., -0.2, &BTreeMap::new());
        assert_eq!(book.unpaid_tax_usd(), 100.);
        assert_eq!(book.net_worth_f64(), -100.);
    }

    #[test]
    fn nominal_principal_survives_inflation_deflation_and_unfunded_retries() {
        let mut book = PortfolioState::new(0., 0.);
        book.carry_unpaid_tax(TaxObligation {
            jurisdiction: TaxJurisdiction::Us,
            year: TaxYear(2026),
            amount: Currency::from_f64(80.),
        });
        for (inflation, real_due) in [(0.25, 64.), (-0.2, 80.)] {
            book.grow_with_nominal_contracts(0., 0., inflation, &BTreeMap::new());
            assert!((book.unpaid_tax_usd() - real_due).abs() < 1e-10);
            assert!((book.net_worth_f64() + real_due).abs() < 1e-10);
            let due = book.take_unpaid_tax_for_payment();
            assert_eq!(due.len(), 1);
            assert_eq!(due[0].year, TaxYear(2026));
            assert_eq!(due[0].jurisdiction, TaxJurisdiction::Us);
            assert!((due[0].amount.to_f64_lossy() - real_due).abs() < 1e-10);
            book.carry_unpaid_tax(due.into_iter().next().unwrap());
            assert_eq!(book, book.clone_without_lots());
        }
    }
}
