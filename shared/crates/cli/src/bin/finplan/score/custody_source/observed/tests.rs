use super::*;
use crate::opening_trades::{batch::PreparedBatch, tests::with_native_source_fixture};

pub(in super::super) fn declaration(loaded: &plan_loader::LoadedPlan, base: &Path) -> Value {
    let inventory = super::super::inventory::describe(loaded, base).unwrap();
    let account = &inventory["accounts"]["roth"];
    let lots: Vec<_> = account["lots"]
        .as_array()
        .unwrap()
        .iter()
        .map(|lot| {
            json!({"row":lot["row"],"symbol":lot["symbol"],"quantity":lot["quantity"],
            "market_unit_price":lot["market_unit_price"],"reported_source":lot["reported_source"],
            "property":{"identity":format!("estimated-{}",lot["symbol"].as_str().unwrap()),
                "shares_per_native_unit":"1"}})
        })
        .collect();
    json!({"owner":account["owner"],"currency":account["compiled_currency"],
        "provenance":"synthetic test plan, not broker evidence",
        "basis":{"kind":"modeled_estimate","assumption":"Compiled retirement allocation; units are modeled, not reported shares"},
        "lots":lots,
        "purchases":{"equity":{"VT":{"fraction":1.0,"opening_price_usd":100.0}},
            "bond":{"VGSH":{"fraction":1.0,"opening_price_usd":50.0}}},
        "purchase_properties":{"VT":{"identity":"estimated-VT","shares_per_native_unit":"1"},
            "VGSH":{"identity":"estimated-VGSH","shares_per_native_unit":"1"}}})
}

fn fixture(check: impl FnOnce(&Path, &Request, Value)) {
    with_native_source_fixture(|original, request, source, path| {
        let base = path.parent().unwrap();
        let mut raw = super::super::tests::evidence(&original, &source, base);
        let text = std::fs::read_to_string(&path).unwrap().replacen(
            "income: []",
            "  - {name: roth, owner: alice, type: roth_ira, balance: 5000}\nincome: []",
            1,
        );
        std::fs::write(&path, text).unwrap();
        let loaded = plan_loader::load_for_scoring(&path, Some(base), None, 0, None).unwrap();
        raw["household_inputs_sha256"] =
            json!(crate::score_provenance::inputs_sha256(&loaded.expanded, base).unwrap());
        raw["observed_securities"] = json!({"roth":declaration(&loaded, base)});
        check(&path, &request, raw);
    });
}

#[test]
fn estimated_retirement_custody_enters_both_arms_without_tax_pools_or_history_claims() {
    fixture(|path, request, raw| {
        let base = path.parent().unwrap();
        let mut prior = None;
        for _ in 0..2 {
            let loaded = plan_loader::load_for_scoring(path, Some(base), None, 0, None).unwrap();
            let (loaded, source, receipt) =
                super::super::load_bytes(&serde_json::to_vec(&raw).unwrap(), base, loaded, request)
                    .unwrap();
            let review = &receipt["observed_custody"];
            assert_eq!(review["historical_coverage_established"], false);
            assert_eq!(
                review["accounts"]["roth"]["basis"]["kind"],
                "modeled_estimate"
            );
            assert_eq!(review["accounts"]["roth"]["canadian_cost_pooled"], false);
            assert_eq!(review["unbound_market_accounts"], json!([]));
            let book = &source.opening.custody;
            let observed: Vec<_> = book.observed_accounts().collect();
            assert_eq!(observed.len(), 1);
            assert!(book.tax_owner(observed[0].0).is_err());
            let binding = source
                .opening
                .named_binding_sha256(source.names.as_ref().unwrap())
                .unwrap();
            if let Some(previous) = &prior {
                assert_eq!(previous, &binding);
            }
            prior = Some(binding);
            let prepared = PreparedBatch::new(
                request,
                &loaded.compiled.log,
                request.validate(&loaded).unwrap(),
                Some(&source),
            )
            .unwrap();
            for name in ["hold", request.candidates[0].id.as_str()] {
                let arm = prepared.arm(name).unwrap();
                let opening = arm.custody.as_ref().unwrap().executed().clone();
                assert_eq!(opening.custody.observed_accounts().count(), 1);
                sim::opening_sales::initial_state(
                    &arm.log,
                    Some(crate::opening_trades::date(request.as_of)),
                    Some(opening),
                )
                .unwrap();
            }
        }
    });
}

#[test]
fn source_admission_rejects_changed_custody_and_false_reported_provenance() {
    fixture(|path, request, raw| {
        let base = path.parent().unwrap();
        for change in 0..9 {
            let mut bad = raw.clone();
            let observed = &mut bad["observed_securities"]["roth"];
            match change {
                0 => observed["owner"] = json!("unknown"),
                1 => observed["currency"] = json!("CAD"),
                2 => observed["lots"][0]["quantity"] = json!("999999"),
                3 => observed["lots"][0]["row"] = json!(99),
                4 => observed["lots"][0]["symbol"] = json!("OTHER"),
                5 => observed["basis"] = json!({"kind":"reported_positions"}),
                6 => observed["basis"]["assumption"] = json!(" "),
                7 => observed["lots"][0]["property"]["shares_per_native_unit"] = json!("0"),
                _ => observed["lots"][0]["us_per_unit"] = json!("10"),
            }
            let loaded = plan_loader::load_for_scoring(path, Some(base), None, 0, None).unwrap();
            assert!(
                super::super::load_bytes(&serde_json::to_vec(&bad).unwrap(), base, loaded, request)
                    .is_err(),
                "accepted change {change}"
            );
        }
    });
}

#[test]
fn omission_is_explicit_and_a_later_declaration_binds_the_observed_account() {
    fixture(|path, request, mut raw| {
        let base = path.parent().unwrap();
        raw.as_object_mut().unwrap().remove("observed_securities");
        let load = |raw: &Value| {
            let loaded = plan_loader::load_for_scoring(path, Some(base), None, 0, None).unwrap();
            super::super::load_bytes(&serde_json::to_vec(raw).unwrap(), base, loaded, request)
        };
        let (loaded, source, receipt) = load(&raw).unwrap();
        assert_eq!(source.opening.custody.observed_accounts().count(), 0);
        assert_eq!(
            receipt["observed_custody"]["unbound_market_accounts"],
            json!(["roth"])
        );
        raw["observed_securities"] = json!({"roth":declaration(&loaded,base)});
        let (_, source, receipt) = load(&raw).unwrap();
        assert_eq!(source.opening.custody.observed_accounts().count(), 1);
        assert_eq!(receipt["canadian_finalization"]["mode"], "proved_books");
    });
}

#[test]
fn saved_credit_contract_cannot_be_replaced_by_market_purchase_baskets() {
    fixture(|path, request, mut raw| {
        let base = path.parent().unwrap();
        let text = std::fs::read_to_string(path).unwrap().replace(
            "type: roth_ira, balance: 5000",
            "type: 457b, balance: 5000, equity_fraction: 0, retirement_facts: {confirmed_on: 2026-10-05, provenance: household_attestation, annual_nominal_credit: 0.06}",
        );
        std::fs::write(path, text).unwrap();
        let loaded = plan_loader::load_for_scoring(path, Some(base), None, 0, None).unwrap();
        raw["household_inputs_sha256"] =
            json!(crate::score_provenance::inputs_sha256(&loaded.expanded, base).unwrap());
        let declaration = declaration(&loaded, base);
        raw.as_object_mut().unwrap().remove("observed_securities");
        let (_, _, receipt) =
            super::super::load_bytes(&serde_json::to_vec(&raw).unwrap(), base, loaded, request)
                .unwrap();
        assert_eq!(
            receipt["observed_custody"]["credited_contract_accounts"],
            json!(["roth"])
        );
        assert_eq!(
            receipt["observed_custody"]["unbound_market_accounts"],
            json!([])
        );
        raw["observed_securities"] = json!({"roth":declaration});
        let loaded = plan_loader::load_for_scoring(path, Some(base), None, 0, None).unwrap();
        let error =
            super::super::load_bytes(&serde_json::to_vec(&raw).unwrap(), base, loaded, request)
                .err()
                .unwrap();
        assert!(error.to_string().contains("credited contract"), "{error}");
    });
}

/// Name each security `declared` holds or buys the property the taxable
/// accounts' evidence in `raw` names it, where it names one.
fn same_properties(raw: &Value, declared: &mut Value) {
    let mut names: BTreeMap<String, Value> = BTreeMap::new();
    for account in raw["securities"].as_object().unwrap().values() {
        for lot in account["lots"].as_array().unwrap() {
            let symbol = lot["symbol"].as_str().unwrap().to_owned();
            names.insert(symbol, lot["property"]["identity"].clone());
        }
        for (symbol, property) in account["purchase_properties"].as_object().unwrap() {
            names.insert(symbol.clone(), property["identity"].clone());
        }
    }
    for lot in declared["lots"].as_array_mut().unwrap() {
        if let Some(identity) = names.get(lot["symbol"].as_str().unwrap()) {
            lot["property"]["identity"] = identity.clone();
        }
    }
    for (symbol, property) in declared["purchase_properties"].as_object_mut().unwrap() {
        if let Some(identity) = names.get(symbol) {
            property["identity"] = identity.clone();
        }
    }
}

/// Pooled scoring has no tax-free sale path: a TFSA or an HSA, in which a
/// country taxes what arises, must be declared in the observed custody
/// evidence, and a plan that leaves one out is refused, naming it. Declared,
/// an HSA keeps its Canadian cost in its owner's pool and a TFSA does not.
#[test]
fn an_undeclared_tfsa_or_hsa_refuses_the_plan() {
    for (kind, pooled) in [("tfsa", false), ("hsa", true)] {
        fixture(|path, request, mut raw| {
            let base = path.parent().unwrap();
            let text = std::fs::read_to_string(path)
                .unwrap()
                .replace("type: roth_ira", &format!("type: {kind}"));
            std::fs::write(path, text).unwrap();
            let loaded = plan_loader::load_for_scoring(path, Some(base), None, 0, None).unwrap();
            raw["household_inputs_sha256"] =
                json!(crate::score_provenance::inputs_sha256(&loaded.expanded, base).unwrap());
            let mut declared = declaration(&loaded, base);
            if pooled {
                // The household names identical properties by one security:
                // the HSA's shares of a security the taxable account holds are
                // that account's property, pooled with it.
                same_properties(&raw, &mut declared);
            }
            raw.as_object_mut().unwrap().remove("observed_securities");
            let load = |raw: &Value| {
                let loaded =
                    plan_loader::load_for_scoring(path, Some(base), None, 0, None).unwrap();
                super::super::load_bytes(&serde_json::to_vec(raw).unwrap(), base, loaded, request)
            };
            let error = load(&raw).err().unwrap().to_string();
            assert!(
                error.contains("must be declared in the observed custody evidence")
                    && error.ends_with(": roth"),
                "{kind}: {error}"
            );
            raw["observed_securities"] = json!({ "roth": declared });
            let (_, source, receipt) = load(&raw).unwrap();
            let review = &receipt["observed_custody"];
            assert_eq!(review["accounts"]["roth"]["canadian_cost_pooled"], pooled);
            assert_eq!(review["unbound_market_accounts"], json!([]));
            let book = &source.opening.custody;
            let wrapper =
                |k: domain::AccountType| matches!(k, AccountType::Tfsa | AccountType::Hsa);
            let id = book
                .tax_accounts()
                .chain(book.observed_accounts())
                .map(|(id, _)| id)
                .find(|id| book.account_type(*id).is_some_and(wrapper))
                .unwrap();
            assert_eq!(book.tax_owner(id).is_ok(), pooled, "{kind}");
            assert!(book.custody_owner(id).is_ok());
        });
    }
}
