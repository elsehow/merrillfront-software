//! Preserve the whole replacement journal, including consumed US capacity.
//! Original report evidence is rebound from the admitted source, never decoded
//! into a new BoundHistory or replaced by current holdings.
use super::*;
use crate::opening_sales::history::AcquisitionHistory;
use tax::ca::acb_book::Book;

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Archive {
    schema_version: u32,
    #[serde(default)]
    household_us: bool,
    #[serde(default)]
    spousal_scope: Option<Vec<spousal::Marriage>>,
    #[serde(default)]
    us_assumptions: std::collections::BTreeSet<String>,
    canadian_windows: canadian_window::Windows,
    canadian_finalization: Option<canadian_finalization::archive::Archive>,
    next_acquisition_order: u64,
    original_history: Option<serde_json::Value>,
    prior_windows: Vec<PriorPurchaseWindow>,
    pending_reversals: Vec<AcquisitionReversal>,
    opening_seeded: bool,
    sales: Vec<(AccountId, Vec<LossSale>)>,
    #[serde(default)]
    inherited_losses: Vec<inheritance::InheritedLossWindow>,
    #[serde(default)]
    spousal_death_loss_convention: bool,
    #[serde(default)]
    closed_inherited_losses: Vec<inheritance::InheritedLossWindow>,
    acquisitions: Vec<((AccountId, LotId), AcquisitionCapacity)>,
    parts: Vec<((AccountId, LotId), AcquisitionPart)>,
}

impl ReplacementJournal {
    pub(crate) fn archive(&self, book: Option<&Book>) -> Result<Archive, &'static str> {
        Ok(Archive {
            schema_version: if self.household_us { 4 } else { 3 },
            household_us: self.household_us,
            spousal_scope: self.spousal_scope.clone(),
            us_assumptions: self.us_assumptions.clone(),
            inherited_losses: self.inherited_losses.clone(),
            spousal_death_loss_convention: self.spousal_death_loss_convention,
            closed_inherited_losses: self.closed_inherited_losses.clone(),
            canadian_windows: self.canadian_windows.clone(),
            canadian_finalization: self
                .canadian_finalization
                .as_ref()
                .map(|s| s.archive(book.ok_or("Canadian finalization lacks its Book")?))
                .transpose()?,
            next_acquisition_order: self.next_acquisition_order,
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
        book: Option<&Book>,
        history: Option<&AcquisitionHistory>,
        accounts: &BTreeMap<AccountId, RuntimeAccount>,
    ) -> Result<ReplacementJournal, &'static str> {
        let supplied = history
            .map(serde_json::to_value)
            .transpose()
            .map_err(|_| "cannot bind original acquisition history")?;
        if ![1, 2, 3, 4].contains(&self.schema_version) || supplied != self.original_history {
            return Err("replacement archive version or original acquisition history differs");
        }
        let state = ReplacementJournal {
            household_us: self.household_us,
            spousal_scope: self.spousal_scope.clone(),
            us_assumptions: self.us_assumptions.clone(),
            inherited_losses: self.inherited_losses.clone(),
            spousal_death_loss_convention: self.spousal_death_loss_convention,
            closed_inherited_losses: self.closed_inherited_losses.clone(),
            canadian_windows: self.canadian_windows.clone(),
            canadian_finalization: self
                .canadian_finalization
                .as_ref()
                .map(|s| s.restore(book.ok_or("Canadian finalization lacks its Book")?))
                .transpose()?,
            next_acquisition_order: self.next_acquisition_order,
            original_history: history.cloned(),
            prior_windows: self.prior_windows.clone(),
            pending_reversals: self.pending_reversals.clone(),
            opening_seeded: self.opening_seeded,
            sales: unique(&self.sales)?,
            acquisitions: unique(&self.acquisitions)?,
            parts: unique(&self.parts)?,
        };
        if (self.schema_version == 4) != state.household_us
            || (state.household_us && (book.is_none() || state.canadian_finalization.is_none()))
        {
            return Err("archived household matching lacks its accounting contract");
        }
        if let Some(scope) = &state.spousal_scope {
            if !state.household_us {
                return Err("spousal scope lacks native matching");
            }
            spousal::validate(scope)?;
        }
        if state.us_assumptions.iter().any(|code| {
            code != spousal::SPOUSE_IRA_ASSUMPTION
                && code != inheritance::SPOUSAL_DEATH_LOSS_CONVENTION
        }) || (!state.us_assumptions.is_empty()
            && state.spousal_scope.as_ref().is_none_or(Vec::is_empty))
        {
            return Err("invalid US replacement assumption history");
        }
        if (state.spousal_death_loss_convention
            && (!state.household_us || state.spousal_scope.is_none()))
            || (state
                .us_assumptions
                .contains(inheritance::SPOUSAL_DEATH_LOSS_CONVENTION)
                == state.closed_inherited_losses.is_empty())
        {
            return Err("invalid spousal death loss convention history");
        }
        let nonnegative = |x: f64| x.is_finite() && x >= 0.;
        let observed = |id: &AccountId| {
            book.is_some_and(|book| book.custody_owner(*id).is_ok() && book.tax_owner(*id).is_err())
        };
        let admitted_ira = |id: &AccountId| {
            state.household_us
                && accounts.get(id).is_some_and(|a| {
                    matches!(
                        a.account_type,
                        domain::AccountType::RothIra | domain::AccountType::TraditionalIra
                    )
                })
        };
        // Require the representation actually used by this account's admitted
        // custody path. Taxable and explicitly observed accounts share exact
        // custody, without conferring the same loss or basis treatment.
        let requires_exact_custody = |id: &AccountId| -> Result<bool, &'static str> {
            let account = accounts
                .get(id)
                .ok_or("archived acquisition account is missing")?;
            let taxable = matches!(
                account.account_type,
                domain::AccountType::Taxable | domain::AccountType::CaNonRegistered
            );
            if let Some(book) = book {
                if taxable {
                    book.tax_owner(*id)?;
                } else if book.tax_owner(*id).is_ok() {
                    return Err("archived retirement custody is bound as taxable");
                }
            }
            Ok(book.is_some_and(|book| book.custody_owner(*id).is_ok()))
        };
        if let Some(book) = book {
            state.canadian_windows.validate_book(book)?;
        }
        let mut interrupted = std::collections::BTreeSet::new();
        for record in state
            .inherited_losses
            .iter()
            .chain(&state.closed_inherited_losses)
        {
            record.validate(book.ok_or("inherited loss window lacks its book")?)?;
            if !interrupted.insert((record.account, record.source.acb_transaction)) {
                return Err("duplicate unresolved inherited loss window");
            }
            if state
                .sales
                .get(&record.account)
                .into_iter()
                .flatten()
                .any(|sale| sale.source.acb_transaction == record.source.acb_transaction)
            {
                return Err("unresolved inherited loss also has active matching capacity");
            }
        }
        for record in &state.closed_inherited_losses {
            if !state.spousal_death_loss_convention
                || !state.spousal_scope.as_ref().is_some_and(|scope| {
                    spousal::closed_by_inheritance(
                        scope,
                        record.seller,
                        record.heir,
                        record.sold_at,
                        record.inherited_at,
                    )
                })
            {
                return Err("closed inherited loss lacks bound spousal death convention");
            }
        }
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
        for ((account, _), acquisition) in &state.acquisitions {
            let exact_custody = requires_exact_custody(account)?;
            if observed(account)
                && ((!admitted_ira(account)
                    && (acquisition.us_purchase_eligible || acquisition.us_used != 0.))
                    || acquisition.ca_used != 0.)
            {
                return Err("observed custody has unadmitted replacement treatment");
            }
            if !nonnegative(acquisition.purchased_shares)
                || acquisition.purchased_shares == 0.
                || !nonnegative(acquisition.us_used)
                || (acquisition.exact.is_none()
                    && acquisition.us_used > acquisition.purchased_shares)
                || !nonnegative(acquisition.ca_used)
                || (acquisition.exact.is_none()
                    && acquisition.ca_used > acquisition.purchased_shares)
                || acquisition.order >= state.next_acquisition_order
                || !orders.insert(acquisition.order)
            {
                return Err("invalid archived acquisition capacity");
            }
            match &acquisition.exact {
                Some(exact)
                    if exact_custody
                        && display_units(&exact.purchased)
                            == Some(acquisition.purchased_shares)
                        && display_units(&exact.us_used) == Some(acquisition.us_used)
                        && display_units(&exact.ca_used) == Some(acquisition.ca_used)
                        && exact.us_used <= exact.purchased
                        && exact.ca_used <= exact.purchased => {}
                None if !exact_custody => {}
                _ => return Err("archived acquisition lacks consistent exact custody capacity"),
            }
        }
        for ((account, lot), part) in &state.parts {
            let exact_custody = requires_exact_custody(account)?;
            if observed(account) && ((part.us_matched && !admitted_ira(account)) || part.ca_matched)
            {
                return Err("observed custody has unadmitted replacement treatment");
            }
            let acquisition = state
                .acquisitions
                .get(&(*account, part.acquisition))
                .ok_or("archived part lost its acquisition")?;
            if !nonnegative(part.partition_quantity)
                || (exact_custody != part.exact_span.is_some())
                || !nonnegative(part.start)
                || !nonnegative(part.end)
                || (part.exact_span.is_none()
                    && (part.end < part.start || part.end > acquisition.purchased_shares))
                || part.exact_span.as_ref().is_some_and(|(a, b)| {
                    b < a
                        || (self.schema_version == 1
                            && (a.to_decimal().is_none() || b.to_decimal().is_none()))
                })
            {
                return Err("invalid archived acquisition part");
            }
            if let Some((start, end)) = &part.exact_span {
                if acquisition
                    .exact
                    .as_ref()
                    .is_none_or(|c| end > &c.purchased)
                {
                    return Err("archived part exceeds exact acquisition capacity");
                }
                let held = book
                    .ok_or("native acquisition lineage lacks custody book")?
                    .native_position(*account, *lot)?
                    .1;
                if end.checked_sub(start).is_none_or(|width| width < held) {
                    return Err("archived acquisition lineage is smaller than live custody");
                }
            }
        }
        if state
            .sales
            .iter()
            .any(|(account, sales)| observed(account) && !sales.is_empty())
        {
            return Err("observed retirement custody cannot carry taxable loss sales");
        }
        for (account, sale) in state
            .sales
            .iter()
            .flat_map(|(id, sales)| sales.iter().map(move |s| (id, s)))
        {
            if !sale.source.tax.valid_us_character() {
                return Err("invalid archived US loss character");
            }
            if let Some(scale) = sale.us_property_scale {
                if !state.household_us
                    || scale <= rust_decimal::Decimal::ZERO
                    || book
                        .ok_or("archived property loss lacks its book")?
                        .property_units(*account, sale.source.lot_id)?
                        .1
                        != scale
                {
                    return Err("archived loss property coordinates differ from custody");
                }
            }
            if ![sale.us.shares, sale.us.loss, sale.ca.shares, sale.ca.loss]
                .into_iter()
                .all(nonnegative)
            {
                return Err("invalid archived outstanding replacement loss");
            }
            for (balance, scale) in [
                (
                    &sale.us,
                    sale.us_property_scale.unwrap_or(rust_decimal::Decimal::ONE),
                ),
                (&sale.ca, rust_decimal::Decimal::ONE),
            ] {
                match &balance.exact_shares {
                    Some(remaining)
                        if sale.source.exact_quantity.is_some_and(|source| {
                            ExactUnits::from_decimal(source.amount())
                                .multiply_decimal_units(scale)
                                .is_some_and(|source| remaining <= &source)
                                && display_units(remaining) == Some(balance.shares)
                        }) => {}
                    None if sale.source.exact_quantity.is_none() || balance.shares == 0. => {}
                    _ => return Err("archived loss lacks consistent exact source capacity"),
                }
            }
        }
        if state.pending_reversals.iter().any(|r| {
            !r.amount.is_finite()
                || (state.household_us && r.source_at.is_none())
                || r.source_at.is_some_and(|sold| {
                    sold > r.at || !WINDOW.contains_delta(sold.days_until(&r.at))
                })
        }) {
            return Err("invalid archived replacement adjustment");
        }
        if let Some(finalization) = &state.canadian_finalization {
            for id in book
                .ok_or("Canadian finalization lacks its Book")?
                .sale_transactions()
            {
                let represented = finalization.accounts_for(id)
                    + usize::from(state.canadian_windows.source_sale(id).is_some());
                if represented != 1 {
                    return Err(
                        "archived Canadian queues do not cover every recorded disposition exactly once",
                    );
                }
            }
        }
        Ok(state)
    }
}
