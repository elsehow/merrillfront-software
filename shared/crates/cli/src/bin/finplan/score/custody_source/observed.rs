//! Explicit non-taxable custody evidence for the shared native book. These
//! bindings do not establish historical purchases, affiliation or tax treatment.
use super::*;
use domain::{
    id::{AccountId, LotId, MemberId},
    tax_attribution::TaxAttribution,
};
use serde_json::{Value, json};
use std::collections::{BTreeSet, HashMap};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Evidence {
    owner: String,
    currency: CurrencyFacet,
    provenance: String,
    basis: Basis,
    lots: Vec<Lot>,
    purchases: PurchasePolicy,
    purchase_properties: BTreeMap<Symbol, Property>,
}

#[derive(Deserialize, serde::Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum Basis {
    ReportedPositions,
    ModeledEstimate { assumption: String },
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Lot {
    row: usize,
    symbol: Symbol,
    #[serde(with = "domain::decimal_serde")]
    quantity: Decimal,
    market_unit_price: Currency<USD>,
    reported_source: Option<portfolio::events::ReportedLotSource>,
    property: Property,
}

pub(super) struct Admitted {
    pub names: BTreeMap<String, AccountId>,
    pub purchase_policies: BTreeMap<AccountId, PurchasePolicy>,
    pub purchase_properties: BTreeMap<AccountId, BTreeMap<Symbol, PurchaseProperty>>,
    pub properties: BTreeSet<String>,
    pub receipt: Value,
}

fn market_wrapper(kind: AccountType) -> bool {
    !matches!(
        kind,
        AccountType::Taxable
            | AccountType::CaNonRegistered
            | AccountType::Cash
            | AccountType::Ucrp
            | AccountType::InsuranceCashValue
    )
}

/// The property the evidence names each security of the observed accounts
/// whose Canadian cost Canada pools with their owner's (a 529 plan or an
/// HSA, `tax::custody::pools_canadian_cost`): from their lots and their
/// purchases.
pub(super) fn pooled_property_names(
    declared: &BTreeMap<String, Evidence>,
    named: &[plan_loader::retirement::BoundContinuation],
) -> Result<Vec<(Symbol, String)>> {
    let mut names = Vec::new();
    for (name, evidence) in declared {
        let pooled = named.iter().any(|a| {
            &a.contract.name == name && tax::custody::pools_canadian_cost(a.contract.account_type)
        });
        if !pooled {
            continue;
        }
        let properties = evidence
            .lots
            .iter()
            .map(|lot| (&lot.symbol, &lot.property))
            .chain(&evidence.purchase_properties);
        for (symbol, property) in properties {
            names.push((symbol.clone(), property.native()?.property));
        }
    }
    Ok(names)
}

pub(super) fn admit(
    declared: &BTreeMap<String, Evidence>,
    named: &[plan_loader::retirement::BoundContinuation],
    members: &HashMap<String, MemberId>,
    accounts: &BTreeMap<AccountId, portfolio::Account>,
    holdings: &portfolio::Holdings,
    sources: &BTreeMap<(AccountId, LotId), portfolio::events::ReportedLotSource>,
    book: &mut tax::custody::Custody,
) -> Result<Admitted> {
    let ids: BTreeMap<_, _> = named
        .iter()
        .map(|a| (a.contract.name.clone(), a.id))
        .collect();
    let credited: BTreeSet<_> = named
        .iter()
        .filter(|a| a.contract.annual_nominal_credit.is_some())
        .map(|a| a.contract.name.clone())
        .collect();
    let mut selected = BTreeMap::new();
    let mut bindings = vec![];
    let mut result = Admitted {
        names: BTreeMap::new(),
        purchase_policies: BTreeMap::new(),
        purchase_properties: BTreeMap::new(),
        properties: BTreeSet::new(),
        receipt: Value::Null,
    };
    // A country taxes what arises in a TFSA, a 529 plan or an HSA
    // (`tax::treatment`). Left out of the book, its sales would be taxed
    // nowhere: pooled scoring has no tax-free sale path, so refuse the plan.
    for (name, id) in &ids {
        let kind = accounts
            .get(id)
            .context("named account has no compiled source")?
            .account_type;
        ensure!(
            declared.contains_key(name)
                || tax::treatment::BOTH.iter().all(|t| t.shelters(kind))
                || !market_wrapper(kind),
            "a TFSA, a 529 plan or an HSA must be declared in the observed custody evidence, \
             as a country taxes what arises in it and its sales would otherwise be taxed \
             nowhere: {name}"
        );
    }
    let mut receipts = BTreeMap::new();
    for (name, evidence) in declared {
        ensure!(
            !credited.contains(name),
            "credited contract cannot use observed market purchase baskets: {name}"
        );
        let id = *ids
            .get(name)
            .context("observed custody names an unknown account")?;
        let account = accounts
            .get(&id)
            .context("observed account has no compiled source")?;
        let owner = *members
            .get(&evidence.owner)
            .context("observed custody names an unknown owner")?;
        ensure!(
            market_wrapper(account.account_type),
            "observed custody must name a non-taxable market account: {name}"
        );
        ensure!(
            account.tax_attribution == TaxAttribution::SoleOwner(owner),
            "observed owner differs from the saved account: {name}"
        );
        ensure!(
            account.currency == evidence.currency && evidence.currency == CurrencyFacet::Usd,
            "observed execution requires the saved USD account currency: {name}"
        );
        ensure!(
            !evidence.provenance.trim().is_empty(),
            "observed custody needs provenance: {name}"
        );
        if let Basis::ModeledEstimate { assumption } = &evidence.basis {
            ensure!(
                !assumption.trim().is_empty(),
                "modeled custody needs an explicit assumption: {name}"
            );
        }
        let held = holdings
            .per_account
            .get(&id)
            .context("observed holdings are missing")?;
        ensure!(
            held.lots.len() == evidence.lots.len(),
            "observed custody omits or adds source lots: {name}"
        );
        for (row, (lot, actual)) in evidence.lots.iter().zip(&held.lots).enumerate() {
            ensure!(
                lot.row == row
                    && lot.symbol == actual.symbol
                    && lot.quantity == actual.quantity.amount()
                    && lot.market_unit_price == actual.market_unit_price
                    && lot.reported_source.as_ref() == sources.get(&(id, actual.id)),
                "observed identity/quantity/quote/source mismatch for {name} row {row}"
            );
            if matches!(evidence.basis, Basis::ReportedPositions) && lot.quantity > Decimal::ZERO {
                ensure!(
                    lot.reported_source.is_some(),
                    "unreported custody cannot claim reported positions: {name}"
                );
            }
            let property = lot.property.native()?;
            result.properties.insert(property.property.clone());
            if lot.quantity > Decimal::ZERO {
                bindings.push(tax::custody::PropertyBinding {
                    account: id,
                    lot: actual.id,
                    property: property.property,
                    shares_per_native_unit: property.shares_per_native_unit,
                });
            }
        }
        let purchase_properties = evidence
            .purchase_properties
            .iter()
            .map(|(symbol, property)| {
                let property = property.native()?;
                result.properties.insert(property.property.clone());
                Ok((symbol.clone(), property))
            })
            .collect::<Result<_>>()?;
        result.names.insert(name.clone(), id);
        selected.insert(id, account.clone());
        result
            .purchase_policies
            .insert(id, evidence.purchases.clone());
        result.purchase_properties.insert(id, purchase_properties);
        // Canada taxes what arises in a 529 plan or an HSA, so the book keeps
        // its Canadian cost in its owner's pools, from its opening lots.
        receipts.insert(name, json!({"owner":evidence.owner,"currency":evidence.currency,
            "provenance":evidence.provenance,"basis":evidence.basis,"opening_lots":evidence.lots.len(),
            "acquisition_history_inferred":false,"tax_treatment_inferred":false,
            "canadian_cost_pooled":tax::custody::pools_canadian_cost(account.account_type)}));
    }
    book.bind_observed_holdings(&selected, holdings, &bindings)
        .map_err(anyhow::Error::msg)?;
    let unbound: Vec<_> = ids
        .iter()
        .filter_map(|(name, id)| {
            (!credited.contains(name)
                && accounts
                    .get(id)
                    .is_some_and(|account| market_wrapper(account.account_type))
                && !declared.contains_key(name))
            .then_some(name)
        })
        .collect();
    result.receipt = json!({"scope":"explicitly_named_custody_only","accounts":receipts,
        "unbound_market_accounts":unbound,"credited_contract_accounts":credited,"independently_verified":false,
        "historical_coverage_established":false,"tax_treatment_inferred":false});
    Ok(result)
}

#[cfg(test)]
pub(super) mod tests;
