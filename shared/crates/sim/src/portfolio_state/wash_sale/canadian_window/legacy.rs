//! Frozen schema 2/3 observation before mixed US loss character.
use super::*;

#[derive(serde::Serialize, serde::Deserialize)]
pub(super) struct Observation {
    account: AccountId,
    member: MemberId,
    disposed_at: Date,
    closes_at: Date,
    source_sale: crate::realization::legacy::Line,
    source_valuation: AccountingValuation,
    model_observed_from: Option<Date>,
    model_purchases: Vec<ModelPurchase>,
    closing_custody: ClosingCustody,
}
impl From<&CanadianWindowObservation> for Observation {
    fn from(o: &CanadianWindowObservation) -> Self {
        Self {
            account: o.account,
            member: o.member,
            disposed_at: o.disposed_at,
            closes_at: o.closes_at,
            source_sale: (&o.source_sale).into(),
            source_valuation: o.source_valuation,
            model_observed_from: o.model_observed_from,
            model_purchases: o.model_purchases.clone(),
            closing_custody: o.closing_custody.clone(),
        }
    }
}
impl From<Observation> for CanadianWindowObservation {
    fn from(o: Observation) -> Self {
        Self {
            account: o.account,
            member: o.member,
            disposed_at: o.disposed_at,
            closes_at: o.closes_at,
            source_sale: o.source_sale.into(),
            source_valuation: o.source_valuation,
            model_observed_from: o.model_observed_from,
            model_purchases: o.model_purchases,
            closing_custody: o.closing_custody,
        }
    }
}
