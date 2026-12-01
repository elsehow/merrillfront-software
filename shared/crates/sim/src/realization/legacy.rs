//! Frozen sale shapes before mixed US gain character. Codec adapters only;
//! economic posting always uses the current SoldLotTax implementation.
use super::*;

#[derive(serde::Serialize, serde::Deserialize)]
pub(crate) struct Tax {
    symbol: domain::symbol::Symbol,
    acquired_at: Date,
    purchased_at: Option<Date>,
    us_facet: TaxFacet,
    us_gain: f64,
    ca_gain: f64,
}
impl From<&SoldLotTax> for Tax {
    fn from(t: &SoldLotTax) -> Self {
        assert_eq!(
            t.us_short_term_loss_as_long_term, 0.,
            "mixed character needs a new receipt version"
        );
        Self {
            symbol: t.symbol.clone(),
            acquired_at: t.acquired_at,
            purchased_at: t.purchased_at,
            us_facet: t.us_facet,
            us_gain: t.us_gain,
            ca_gain: t.ca_gain,
        }
    }
}
impl From<Tax> for SoldLotTax {
    fn from(t: Tax) -> Self {
        Self {
            symbol: t.symbol,
            acquired_at: t.acquired_at,
            purchased_at: t.purchased_at,
            us_facet: t.us_facet,
            us_gain: t.us_gain,
            ca_gain: t.ca_gain,
            us_short_term_loss_as_long_term: 0.,
        }
    }
}

#[derive(serde::Serialize, serde::Deserialize)]
pub(crate) struct Line {
    lot_id: LotId,
    quantity: f64,
    exact_quantity: Option<domain::quantity::Quantity<domain::quantity::Share>>,
    acb_transaction: Option<u64>,
    unit_proceeds: f64,
    tax: Tax,
}
impl From<&SellLine> for Line {
    fn from(s: &SellLine) -> Self {
        Self {
            lot_id: s.lot_id,
            quantity: s.quantity,
            exact_quantity: s.exact_quantity,
            acb_transaction: s.acb_transaction,
            unit_proceeds: s.unit_proceeds,
            tax: (&s.tax).into(),
        }
    }
}
impl From<Line> for SellLine {
    fn from(s: Line) -> Self {
        Self {
            lot_id: s.lot_id,
            quantity: s.quantity,
            exact_quantity: s.exact_quantity,
            acb_transaction: s.acb_transaction,
            unit_proceeds: s.unit_proceeds,
            tax: s.tax.into(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn frozen_tax_payload_reads_the_original_six_fields_without_added_bytes() {
        let old = (
            domain::symbol::Symbol::new("VGSH"),
            Date::from_ymd(2025, 1, 1).unwrap(),
            Some(Date::from_ymd(2025, 1, 1).unwrap()),
            TaxFacet::RealizedSTCGUS,
            -250.,
            60.,
        );
        let bytes = bincode::serialize(&old).unwrap();
        let current: SoldLotTax = bincode::deserialize::<Tax>(&bytes).unwrap().into();
        assert_eq!(current.us_short_term_loss_as_long_term, 0.);
        assert_eq!(bincode::serialize(&Tax::from(&current)).unwrap(), bytes);
        let income = current.us_income();
        assert_eq!((income[0].amount, income[1].amount), (0., -250.));
    }
}
