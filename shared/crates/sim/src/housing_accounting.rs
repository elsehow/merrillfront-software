//! Cash and service receipts for the shared housing continuation. Housing
//! costs use the ordinary account/lot withdrawal fold; the receipt classifies
//! that funded cash without debiting it again. Sale proceeds are capital,
//! never an earned-income or taxable-income stream.
use crate::{
    PortfolioState,
    action::{AllocationDecision, WithdrawalDecision},
};
use domain::time::Timestamp;
use serde::{Deserialize, Serialize};

mod book;
mod v1;
mod valuation;
pub use book::Book;
pub use book::archive;
pub use valuation::{HousingPrices, HousingValuation};

/// The discrete home actually occupied this month. A purchase is not evidence
/// that this home will still be occupied in a later month or calendar year.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Occupancy {
    pub phase: String,
    pub rung: u8,
    pub owned: bool,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct HousingObservation {
    /// Full essential budget after replacing authored rent with the selected
    /// home's cash requirements. Includes capital required this month.
    pub essential_demand_usd: f64,
    /// The selected housing forecast's flexible target, after removing housing
    /// premiums now funded through essential cash costs. Missing in schemas 1/2.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub flexible_demand_usd: Option<f64>,
    /// None before/after the discrete housing phases; never inferred from an
    /// earlier purchase. A rent choice is recorded explicitly with owned=false.
    pub occupancy: Option<Occupancy>,
}

impl HousingObservation {
    pub fn valid(&self) -> bool {
        self.essential_demand_usd.is_finite()
            && self.essential_demand_usd >= 0.
            && self
                .flexible_demand_usd
                .is_none_or(|x| x.is_finite() && x >= 0.)
            && self.occupancy.as_ref().is_none_or(|o| !o.phase.is_empty())
    }
}

/// Asset disposition facts in the transaction's USD frame. Mortgage payoff is
/// deliberately absent: repaying borrowed principal does not reduce asset gain.
/// Tax eligibility/exclusions belong to the shared tax engine, not this book.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct HomeSale {
    pub key: String,
    pub months_owned: usize,
    pub amount_realized_usd: f64,
    pub purchase_price_usd: f64,
    pub purchase_costs_usd: f64,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct HomeAcquisition {
    pub key: String,
    pub purchase_price_usd: f64,
    pub purchase_costs_usd: f64,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct HomeSaleTax {
    pub key: String,
    pub member: domain::id::MemberId,
    pub adjusted_basis_usd: f64,
    pub exclusion_used_usd: f64,
    pub us_short_term_usd: f64,
    pub us_long_term_usd: f64,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct HousingReceipt {
    /// None means historical real-CAD accounting with unknown source prices.
    /// Some means nominal CAD positions and nominal USD sale/basis/tax facts;
    /// cash and services are still in today's USD, priced at opening.
    pub valuation: Option<HousingValuation>,
    /// Cash included in the month's funded essential withdrawal: down payment,
    /// closing/carrying costs, mortgage payments and any funded sale deficiency.
    pub cash_cost_usd: f64,
    /// Capital received from selling the house, net of selling cost and debt.
    pub sale_proceeds_usd: f64,
    /// Comparable rent for the shelter actually delivered, in real USD.
    pub service_usd: f64,
    pub home_value_cad: f64,
    /// Includes the remaining liability after an underwater sale.
    pub mortgage_balance_cad: f64,
    /// Unfunded carrying bills, retained without modeled interest or late fees.
    pub unpaid_costs_cad: f64,
    pub observation: Option<HousingObservation>,
    pub sales: Vec<HomeSale>,
    pub acquisitions: Vec<HomeAcquisition>,
    pub sale_tax: Vec<HomeSaleTax>,
}

impl HousingReceipt {
    /// PortfolioState's legacy CAD slots are USD-deflated CAD amounts so its
    /// spot-FX multiplication remains today's USD, including negative equity.
    fn position_deflator(&self) -> f64 {
        self.valuation.map_or(1., |v| v.closing.usd_price_level())
    }

    pub fn valid(&self) -> bool {
        self.valuation.is_none_or(|v| v.valid())
            && [
                self.cash_cost_usd,
                self.sale_proceeds_usd,
                self.service_usd,
                self.home_value_cad,
                self.mortgage_balance_cad,
                self.unpaid_costs_cad,
            ]
            .iter()
            .all(|x| x.is_finite() && *x >= 0.0)
            && self
                .observation
                .as_ref()
                .is_none_or(HousingObservation::valid)
            && self.sales.iter().all(|s| {
                !s.key.is_empty()
                    && [
                        s.amount_realized_usd,
                        s.purchase_price_usd,
                        s.purchase_costs_usd,
                    ]
                    .iter()
                    .all(|n| n.is_finite() && *n >= 0.)
            })
            && self.acquisitions.iter().all(|a| {
                !a.key.is_empty()
                    && [a.purchase_price_usd, a.purchase_costs_usd]
                        .iter()
                        .all(|n| n.is_finite() && *n >= 0.)
            })
            && self
                .sale_tax
                .iter()
                .map(|a| &a.key)
                .collect::<std::collections::BTreeSet<_>>()
                .len()
                == self.sale_tax.len()
            && self.sale_tax.iter().all(|a| {
                self.sales.iter().any(|s| s.key == a.key)
                    && [
                        a.adjusted_basis_usd,
                        a.exclusion_used_usd,
                        a.us_short_term_usd,
                        a.us_long_term_usd,
                    ]
                    .iter()
                    .all(|n| n.is_finite() && *n >= 0.)
            })
    }

    /// Whether the essential spending decided covers the cash costs this
    /// receipt counts out of it.
    fn funded_by(&self, decided: &WithdrawalDecision) -> bool {
        self.valid() && self.cash_cost_usd <= decided.essential.to_f64_lossy() + 0.01
    }
}

/// Atomic native account debit plus housing receipt. The policy supplies the
/// actual loan ledger's closing position, not a scheduled amortization balance.
/// The tax sequencer previews the same cash fold using `income_offset`, which
/// includes these sale proceeds. No second exogenous sale credit is permitted.
pub(crate) fn fold(
    prior: PortfolioState,
    withdrawal: &WithdrawalDecision,
    allocation: &AllocationDecision,
    t: Timestamp,
    cash_income_usd: f64,
    receipt: HousingReceipt,
) -> PortfolioState {
    assert!(receipt.funded_by(withdrawal), "unfunded housing receipt");
    assert!(cash_income_usd.is_finite() && cash_income_usd >= 0.0);
    let cash_in = cash_income_usd + receipt.sale_proceeds_usd;
    assert!(
        (withdrawal.income_offset.to_f64_lossy() - cash_in).abs() < 0.01,
        "housing sale cash must match the tax sequencer's funding view"
    );
    let mut next =
        crate::portfolio_state::consumption::fold(prior, withdrawal, allocation, t, cash_in);
    assert!(
        next.housing_receipt.is_none(),
        "multiple housing settlements in one turn"
    );
    next.set_housing_position(crate::portfolio_state::HousingPosition {
        home_value_cad: receipt.home_value_cad / receipt.position_deflator(),
        // Legacy net-worth storage has one liability slot; the receipt
        // preserves the loan/bill distinction for accounting and audit.
        mortgage_balance_cad: (receipt.mortgage_balance_cad + receipt.unpaid_costs_cad)
            / receipt.position_deflator(),
    });
    next.housing_receipt = Some(receipt);
    next
}

#[cfg(test)]
mod tests {

    proptest::proptest! {}
}
