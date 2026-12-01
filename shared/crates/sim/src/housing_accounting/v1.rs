//! Frozen HousingAccounting::Settled schema 1. Never add fields here.
use super::*;

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub(super) struct HousingReceiptV1 {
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

impl From<HousingReceiptV1> for HousingReceipt {
    fn from(old: HousingReceiptV1) -> Self {
        Self {
            valuation: None,
            cash_cost_usd: old.cash_cost_usd,
            sale_proceeds_usd: old.sale_proceeds_usd,
            service_usd: old.service_usd,
            home_value_cad: old.home_value_cad,
            mortgage_balance_cad: old.mortgage_balance_cad,
            unpaid_costs_cad: old.unpaid_costs_cad,
            observation: old.observation,
            sales: old.sales,
            acquisitions: old.acquisitions,
            sale_tax: old.sale_tax,
        }
    }
}

impl From<&HousingReceipt> for HousingReceiptV1 {
    fn from(receipt: &HousingReceipt) -> Self {
        assert!(receipt.valuation.is_none());
        Self {
            cash_cost_usd: receipt.cash_cost_usd,
            sale_proceeds_usd: receipt.sale_proceeds_usd,
            service_usd: receipt.service_usd,
            home_value_cad: receipt.home_value_cad,
            mortgage_balance_cad: receipt.mortgage_balance_cad,
            unpaid_costs_cad: receipt.unpaid_costs_cad,
            observation: receipt.observation.clone(),
            sales: receipt.sales.clone(),
            acquisitions: receipt.acquisitions.clone(),
            sale_tax: receipt.sale_tax.clone(),
        }
    }
}
