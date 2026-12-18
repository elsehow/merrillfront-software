//! Frozen exact-quantity opening receipt, before dated ACB operation IDs.
use super::*;

#[derive(Serialize, Deserialize)]
pub(super) struct Sale {
    pub(crate) account: AccountId,
    pub(crate) owner: MemberId,
    pub(crate) line: Line,
    pub(crate) valuation: AccountingValuation,
}
#[derive(Serialize, Deserialize)]
pub(super) struct Line {
    pub(crate) lot_id: LotId,
    pub(crate) quantity: f64,
    pub(crate) exact_quantity: Option<domain::quantity::Quantity<domain::quantity::Share>>,
    pub(crate) unit_proceeds: f64,
    pub(crate) tax: crate::realization::legacy::Tax,
}
impl From<&OpeningSale> for Sale {
    fn from(sale: &OpeningSale) -> Self {
        Self {
            account: sale.account,
            owner: sale.owner,
            valuation: sale.valuation,
            line: Line {
                lot_id: sale.line.lot_id,
                quantity: sale.line.quantity,
                exact_quantity: sale.line.exact_quantity,
                unit_proceeds: sale.line.unit_proceeds,
                tax: (&sale.line.tax).into(),
            },
        }
    }
}
impl From<Sale> for OpeningSale {
    fn from(sale: Sale) -> Self {
        Self {
            account: sale.account,
            owner: sale.owner,
            valuation: sale.valuation,
            line: SellLine {
                lot_id: sale.line.lot_id,
                quantity: sale.line.quantity,
                exact_quantity: sale.line.exact_quantity,
                acb_transaction: None,
                unit_proceeds: sale.line.unit_proceeds,
                tax: sale.line.tax.into(),
            },
        }
    }
}
