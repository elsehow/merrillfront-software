//! Loss-window state, not legal evidence admission. The enclosing household
//! checkpoint must authenticate these bytes with its Book, original history,
//! completed finalizations, income log and policy. Bound sales are still checked
//! against the native Book by the existing closing path before use.
use super::*;
use std::collections::BTreeSet;

#[derive(serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Archive {
    schema_version: u32,
    first_boundary: Option<Date>,
    last_boundary: Option<Date>,
    pending: Vec<CanadianWindowObservation>,
    // JSON object keys cannot preserve compound native account/lot identities.
    purchases: Vec<((AccountId, LotId), (Symbol, ModelPurchase))>,
}

impl From<Windows> for Archive {
    fn from(state: Windows) -> Self {
        Self {
            schema_version: 1,
            first_boundary: state.first_boundary,
            last_boundary: state.last_boundary,
            pending: state.pending,
            purchases: state.purchases.into_iter().collect(),
        }
    }
}

impl TryFrom<Archive> for Windows {
    type Error = &'static str;
    fn try_from(saved: Archive) -> Result<Self, Self::Error> {
        if saved.schema_version != 1
            || saved.first_boundary.is_some() != saved.last_boundary.is_some()
            || saved.first_boundary > saved.last_boundary
        {
            return Err("invalid Canadian window archive version or clock");
        }
        let mut purchases = BTreeMap::new();
        for (key, (symbol, purchase)) in saved.purchases {
            if key.1 != purchase.lot
                || symbol.as_str().trim().is_empty()
                || purchase.units.amount() <= Decimal::ZERO
                || saved
                    .last_boundary
                    .is_some_and(|last| !retain_purchase(purchase.at, last))
                || purchases.insert(key, (symbol, purchase)).is_some()
            {
                return Err("invalid or duplicate archived Canadian purchase");
            }
        }
        let mut sources = BTreeSet::new();
        for pending in &saved.pending {
            let sale = &pending.source_sale;
            let (_, close) = WINDOW.bounds(naive(pending.disposed_at))?;
            if pending.closes_at != date(close)
                || saved
                    .last_boundary
                    .is_some_and(|last| pending.closes_at < last)
                || pending.model_observed_from != saved.first_boundary
                || pending.closing_custody != ClosingCustody::MissingBook
                || !sale.quantity.is_finite()
                || sale.quantity <= 0.
                || !sale.unit_proceeds.is_finite()
                || sale.unit_proceeds < 0.
                || !sale.tax.valid_us_character()
                || !sale.tax.ca_gain.is_finite()
                || sale.tax.symbol.as_str().trim().is_empty()
                || sale
                    .exact_quantity
                    .is_none_or(|q| q.amount() <= Decimal::ZERO)
                || sale.acb_transaction.is_some_and(|id| !sources.insert(id))
                || (sale.acb_transaction.is_none() && sale.tax.ca_gain >= 0.)
            {
                return Err("invalid or duplicate archived Canadian sale window");
            }
            let mut seen = BTreeMap::new();
            for purchase in &pending.model_purchases {
                if purchase.units.amount() <= Decimal::ZERO
                    || !WINDOW.contains_delta(pending.disposed_at.days_until(&purchase.at))
                    || seen.insert(purchase.lot, purchase).is_some()
                {
                    return Err("invalid archived purchase inside Canadian window");
                }
                if let Some((symbol, retained)) = purchases.get(&(pending.account, purchase.lot))
                    && (symbol != &sale.tax.symbol || retained != purchase)
                {
                    return Err("archived Canadian purchase observations disagree");
                }
            }
            for ((account, lot), (symbol, purchase)) in &purchases {
                if *account == pending.account
                    && *symbol == sale.tax.symbol
                    && WINDOW.contains_delta(pending.disposed_at.days_until(&purchase.at))
                    && seen.get(lot).copied() != Some(purchase)
                {
                    return Err("archived Canadian window lost a retained purchase");
                }
            }
        }
        Ok(Self {
            first_boundary: saved.first_boundary,
            last_boundary: saved.last_boundary,
            pending: saved.pending,
            purchases,
        })
    }
}
