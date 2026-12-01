//! Frozen schema-1 payload: source sales had no ACB transaction identity.
use super::*;

#[derive(serde::Serialize, serde::Deserialize)]
pub(super) struct Sale {
    pub lot_id: LotId,
    pub quantity: f64,
    pub exact_quantity: Option<Quantity<Share>>,
    pub unit_proceeds: f64,
    pub tax: crate::realization::legacy::Tax,
}

#[derive(serde::Serialize, serde::Deserialize)]
pub(super) struct Observation {
    pub account: AccountId,
    pub member: MemberId,
    pub disposed_at: Date,
    pub closes_at: Date,
    pub source_sale: Sale,
    pub source_valuation: AccountingValuation,
    pub model_observed_from: Option<Date>,
    pub model_purchases: Vec<ModelPurchase>,
    pub closing_custody: ClosingCustody,
}

impl From<Observation> for CanadianWindowObservation {
    fn from(old: Observation) -> Self {
        Self {
            account: old.account,
            member: old.member,
            disposed_at: old.disposed_at,
            closes_at: old.closes_at,
            source_sale: SellLine {
                lot_id: old.source_sale.lot_id,
                quantity: old.source_sale.quantity,
                exact_quantity: old.source_sale.exact_quantity,
                acb_transaction: None,
                unit_proceeds: old.source_sale.unit_proceeds,
                tax: old.source_sale.tax.into(),
            },
            source_valuation: old.source_valuation,
            model_observed_from: old.model_observed_from,
            model_purchases: old.model_purchases,
            closing_custody: old.closing_custody,
        }
    }
}
