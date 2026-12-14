//! Preserve the whole replacement journal, including consumed US capacity.
//! Original report evidence is rebound from the admitted source, never decoded
//! into a new BoundHistory or replaced by current holdings.
use super::*;
use crate::opening_sales::history::AcquisitionHistory;

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Archive {
    schema_version: u32,
    #[serde(default)]
    spousal_scope: Option<Vec<spousal::Marriage>>,
    next_acquisition_order: u64,
    #[serde(default)]
    next_sale_order: u64,
    #[serde(default)]
    owners: Vec<(AccountId, TaxAttribution)>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    own_markets: Vec<(AccountId, OwnMarket)>,
    original_history: Option<serde_json::Value>,
    prior_windows: Vec<PriorPurchaseWindow>,
    pending_reversals: Vec<AcquisitionReversal>,
    opening_seeded: bool,
    sales: Vec<(AccountId, Vec<LossSale>)>,
    acquisitions: Vec<((AccountId, LotId), AcquisitionCapacity)>,
    parts: Vec<((AccountId, LotId), AcquisitionPart)>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    unknown_history: Vec<crate::opening_sales::history::missing::UnknownSale>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    affiliate_used: Vec<[f64; 2]>,
    /// Purchases not yet taken onto the proved books: a month's fold's, until
    /// its sales are reported.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    bought: Vec<(AccountId, LotId)>,
}

impl ReplacementJournal {
    pub(crate) fn archive(&self) -> Result<Archive, &'static str> {
        Ok(Archive {
            schema_version: 5,
            spousal_scope: self.spousal_scope.clone(),
            next_acquisition_order: self.next_acquisition_order,
            next_sale_order: self.next_sale_order,
            owners: self
                .owners
                .iter()
                .map(|(id, owners)| (*id, owners.clone()))
                .collect(),
            own_markets: self.own_markets.iter().map(|(id, m)| (*id, *m)).collect(),
            original_history: self
                .original_history
                .as_ref()
                .map(serde_json::to_value)
                .transpose()
                .map_err(|_| "cannot archive original acquisition history")?,
            prior_windows: self.prior_windows.clone(),
            pending_reversals: self.pending_reversals.clone(),
            opening_seeded: self.opening_seeded,
            sales: self.sales.iter().map(|(a, s)| (*a, s.clone())).collect(),
            acquisitions: self
                .acquisitions
                .iter()
                .map(|(k, v)| (*k, v.clone()))
                .collect(),
            parts: self.parts.iter().map(|(k, v)| (*k, v.clone())).collect(),
            unknown_history: self.unknown_history.clone(),
            affiliate_used: self.affiliate_used.clone(),
            bought: self.bought.clone(),
        })
    }
}

fn unique<K: Ord + Clone, V: Clone>(items: &[(K, V)]) -> Result<BTreeMap<K, V>, &'static str> {
    let result: BTreeMap<_, _> = items.iter().cloned().collect();
    if result.len() != items.len() {
        return Err("duplicate archived replacement identity");
    }
    Ok(result)
}

impl Archive {
    pub(crate) fn restore(
        &self,
        history: Option<&AcquisitionHistory>,
        _accounts: &BTreeMap<AccountId, RuntimeAccount>,
    ) -> Result<ReplacementJournal, &'static str> {
        let supplied = history
            .map(serde_json::to_value)
            .transpose()
            .map_err(|_| "cannot bind original acquisition history")?;
        // Versions before 5 may hold a pooled book's state, which is retired.
        if self.schema_version != 5 || supplied != self.original_history {
            return Err("replacement archive version or original acquisition history differs");
        }
        let state = ReplacementJournal {
            spousal_scope: self.spousal_scope.clone(),
            next_acquisition_order: self.next_acquisition_order,
            next_sale_order: self.next_sale_order,
            owners: unique(&self.owners)?,
            own_markets: unique(&self.own_markets)?,
            original_history: history.cloned(),
            prior_windows: self.prior_windows.clone(),
            pending_reversals: self.pending_reversals.clone(),
            opening_seeded: self.opening_seeded,
            sales: {
                let mut sales = unique(&self.sales)?;
                for sale in sales.values_mut().flatten() {
                    sale.complete();
                }
                sales
            },
            acquisitions: unique(&self.acquisitions)?,
            parts: unique(&self.parts)?,
            // The proved books are not archived: a restored path keeps none.
            book_matches: Vec::new(),
            bought: self.bought.clone(),
            unknown_history: self.unknown_history.clone(),
            affiliate_used: self.affiliate_used.clone(),
        };
        if let Some(scope) = &state.spousal_scope {
            spousal::validate(scope)?;
        }
        let nonnegative = |x: f64| x.is_finite() && x >= 0.;
        for window in &state.prior_windows {
            let original = history
                .and_then(|h| h.accounts().find(|(id, _)| *id == window.purchase_account))
                .map(|(_, h)| h)
                .ok_or("archived prior window lost its original account history")?;
            if original
                .inventory()
                .purchases
                .get(window.purchase_index)
                .is_none()
            {
                return Err("archived prior window lost its original purchase");
            }
        }
        let mut orders = std::collections::BTreeSet::new();
        for acquisition in state.acquisitions.values() {
            if !nonnegative(acquisition.purchased_shares)
                || acquisition.purchased_shares == 0.
                || !nonnegative(acquisition.us_used)
                || acquisition.us_used > acquisition.purchased_shares
                || !nonnegative(acquisition.ca_used)
                || acquisition.ca_used > acquisition.purchased_shares
                || acquisition.exact.is_some()
                || acquisition.order >= state.next_acquisition_order
                || !orders.insert(acquisition.order)
            {
                return Err("invalid archived acquisition capacity");
            }
        }
        for ((account, _), part) in &state.parts {
            let acquisition = state
                .acquisitions
                .get(&(*account, part.acquisition))
                .ok_or("archived part lost its acquisition")?;
            if !nonnegative(part.partition_quantity)
                || part.exact_span.is_some()
                || !nonnegative(part.start)
                || !nonnegative(part.end)
                || part.end < part.start
                || part.end > acquisition.purchased_shares
            {
                return Err("invalid archived acquisition part");
            }
        }
        for sale in state.sales.values().flatten() {
            if !sale.source.tax.valid_us_character() {
                return Err("invalid archived US loss character");
            }
            if sale.us_property_scale.is_some()
                || sale.us.exact_shares.is_some()
                || sale.ca.exact_shares.is_some()
                || ![sale.us.shares, sale.us.loss, sale.ca.shares, sale.ca.loss]
                    .into_iter()
                    .all(nonnegative)
            {
                return Err("invalid archived outstanding replacement loss");
            }
        }
        if state.pending_reversals.iter().any(|r| {
            !r.amount.is_finite()
                || r.source_at.is_some_and(|sold| {
                    sold > r.at || !WINDOW.contains_delta(sold.days_until(&r.at))
                })
        }) {
            return Err("invalid archived replacement adjustment");
        }
        Ok(state)
    }
}
