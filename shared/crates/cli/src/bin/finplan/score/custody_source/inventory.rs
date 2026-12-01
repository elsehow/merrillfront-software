//! Read the same compiled opening facts that source admission validates.
//! This is an inventory, not accounting evidence: no property equivalence,
//! historical currency cost, tax treatment or replacement capacity is inferred.
use super::*;
use serde_json::{Value, json};

pub(super) fn lot_facts(
    lot: &portfolio::Lot,
    reported_source: Option<&portfolio::events::ReportedLotSource>,
) -> Value {
    let portfolio::Lot {
        id: _,
        symbol,
        quantity,
        basis,
        market_unit_price,
        acquired_at,
        purchased_at,
    } = lot;
    let portfolio::LotBasis {
        us_per_unit,
        ca_per_unit,
    } = basis;
    json!({"symbol":symbol,"quantity":quantity.amount().to_string(),
        "us_per_unit":us_per_unit,"cad_per_unit":ca_per_unit,
        "market_unit_price":market_unit_price,"acquired_at":acquired_at,
        "purchased_at":purchased_at,"reported_source":reported_source})
}

pub(crate) fn describe(loaded: &plan_loader::LoadedPlan, base: &Path) -> Result<Value> {
    let names = plan_loader::retirement::bind_continuation(
        &loaded.expanded,
        &loaded.compiled.log,
        &loaded.compiled.members,
    )?;
    let accounts = events::project(&loaded.compiled.log, &portfolio::AccountProjection, None)?;
    let holdings = events::project(&loaded.compiled.log, &portfolio::HoldingsProjection, None)?;
    let sources = events::project(
        &loaded.compiled.log,
        &portfolio::OpeningLotSourcesProjection,
        None,
    )?;
    let mut result = BTreeMap::new();
    let mut usd_pool_owners = std::collections::BTreeSet::new();
    for named in names {
        let spec = loaded
            .expanded
            .accounts
            .iter()
            .flatten()
            .find(|a| a.name == named.contract.name)
            .context("inventory account lacks authored facts")?;
        let account = accounts
            .get(&named.id)
            .context("inventory account is missing")?;
        let held = holdings
            .per_account
            .get(&named.id)
            .context("inventory holdings are missing")?;
        let taxable = matches!(
            account.account_type,
            AccountType::Taxable | AccountType::CaNonRegistered
        );
        let cash = account.account_type == AccountType::Cash;
        let native_currency = spec.currency.to_facet();
        let lots: Vec<_> = held
            .lots
            .iter()
            .enumerate()
            .map(|(row, lot)| {
                let mut value = lot_facts(lot, sources.get(&(named.id, lot.id)));
                value["row"] = json!(row);
                value["source_status"] = json!(if sources.contains_key(&(named.id, lot.id)) {
                    "reported_position"
                } else {
                    "compiled_unreported_lot"
                });
                value
            })
            .collect();
        let mut required = Vec::new();
        if taxable {
            required.extend([
                "property_identity_and_native_unit_conversion",
                "continuation_purchase_policy",
                "original_acquisition_history_and_coverage",
            ]);
        }
        if cash && native_currency == CurrencyFacet::Cad {
            required.extend([
                "dated_native_cash_balance",
                "historical_usd_currency_cost",
                "currency_tax_treatment",
                "currency_basis_method",
            ]);
        }
        if (cash && native_currency == CurrencyFacet::Usd) || spec.lots_file.is_some() {
            usd_pool_owners.insert(spec.owner.clone());
        }
        if spec.lots_file.is_some() {
            required.push("broker_cash_report_date_hash_and_valuation_fx");
            required.push("historical_usd_cost_and_treatment_for_any_reported_cad_cash");
        }
        let mut files = BTreeMap::new();
        for (kind, file) in [
            ("lots_file", &spec.lots_file),
            ("opening_basis_file", &spec.opening_basis_file),
        ] {
            if let Some(file) = file {
                let path = base.join(file).canonicalize()?;
                let bytes = std::fs::read(&path)?;
                files.insert(
                    kind,
                    json!({"path":path,"sha256":super::super::output::sha256_hex(&bytes)}),
                );
            }
        }
        result.insert(
            spec.name.clone(),
            json!({
                "owner":spec.owner,"account_type":account.account_type,
                "authored_currency":native_currency,"compiled_currency":account.currency,
                "compiled_balance":held.balance,"authored_native_balance":spec.native_balance,
                "taxable":taxable,"lots":lots,"source_files":files,
                "requires_explicit_declaration":required,
            }),
        );
    }
    Ok(
        json!({"schema_version":1,"kind":"opening_accounting_source_inventory",
        "as_of":loaded.expanded.evaluation_date,
        "household_inputs_sha256":crate::score_provenance::inputs_sha256(&loaded.expanded,base)?,
        "accounts":result,
        "usd_currency_pool_owners_requiring_historical_cad_cost":usd_pool_owners,
        "declaration_classes":{
            "household_facts":["historical_currency_costs","native_cash_balances_and_dates",
                "security_units_and_property_identifiers","acquisition_history_and_account_relationships"],
            "tax_rules":["currency_treatment","currency_basis_method","canadian_window_policy"],
            "continuation_policy":["purchase_policy","minimum_cash_and_reserve"]},
        "facts_status":"compiled_source_values_not_independently_verified",
        "scope":"before_accounting_admission_and_broker_cash_separation",
        "worlds_generated":0,"accounting_admitted":false,
        "recommendation_eligible":false,"execution_authority":false}),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inventory_preserves_reported_rows_and_is_stable_across_compilation() {
        crate::opening_trades::tests::with_native_source_fixture(|_, request, _, path| {
            let base = path.parent().unwrap();
            // The fixture helper has already separated broker cash. Compare
            // two fresh raw compilations, as describe-plan actually receives.
            let loaded = plan_loader::load_for_scoring(&path, Some(base), None, 0, None).unwrap();
            let first = describe(&loaded, base).unwrap();
            let reloaded = plan_loader::load_for_scoring(&path, Some(base), None, 0, None).unwrap();
            assert_eq!(first, describe(&reloaded, base).unwrap());
            let row = &first["accounts"]["broker"]["lots"][0];
            assert_eq!(row["row"], 0);
            assert!(
                row["reported_source"]["positions_sha256"]
                    .as_str()
                    .is_some()
            );
            assert!(row.get("property").is_none());
            assert_eq!(row["source_status"], "reported_position");
            // The raw loader's cash placeholder must not look like an actual
            // reported security. Source admission later separates broker cash.
            assert_eq!(
                first["accounts"]["broker"]["lots"][1]["source_status"],
                "compiled_unreported_lot"
            );
            assert!(first.get("usd_currency_cost_cad").is_none());
            assert_eq!(first["accounting_admitted"], false);
            // Even a caller confusing this inventory with verified evidence
            // cannot use it to admit an opening or run a simulation.
            assert!(
                load_bytes(
                    &serde_json::to_vec(&first).unwrap(),
                    base,
                    reloaded,
                    &request
                )
                .is_err()
            );
        });
    }

    #[test]
    fn cad_balance_does_not_infer_historical_cost_or_investment_treatment() {
        crate::opening_trades::tests::with_native_source_fixture(|original, _, _, path| {
            let base = path.parent().unwrap();
            let owner = &original.expanded.accounts.as_ref().unwrap()[0].owner;
            let mut yaml: serde_yaml::Value =
                serde_yaml::from_str(&std::fs::read_to_string(&path).unwrap()).unwrap();
            yaml["accounts"].as_sequence_mut().unwrap().push(serde_yaml::from_str(&format!(
                "{{name: bank, owner: {owner}, type: cash, currency: cad, native_balance: 1000, balance: 730}}"
            )).unwrap());
            std::fs::write(&path, serde_yaml::to_string(&yaml).unwrap()).unwrap();
            let loaded = plan_loader::load_for_scoring(&path, Some(base), None, 0, None).unwrap();
            let inventory = describe(&loaded, base).unwrap();
            let bank = &inventory["accounts"]["bank"];
            assert_eq!(bank["authored_native_balance"], 1000.);
            assert_eq!(bank["authored_currency"], "Cad");
            assert_eq!(bank["compiled_currency"], "Usd");
            assert!(
                bank["requires_explicit_declaration"]
                    .as_array()
                    .unwrap()
                    .contains(&json!("historical_usd_currency_cost"))
            );
            assert!(bank.get("cost_usd").is_none());
            assert!(bank.get("treatment").is_none());
        });
    }
}
