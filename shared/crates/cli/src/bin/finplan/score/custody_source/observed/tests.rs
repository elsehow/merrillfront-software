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
            assert_eq!(review["unbound_market_accounts"], json!([]));
            let book = &source.opening.book;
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
                assert_eq!(opening.book.observed_accounts().count(), 1);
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
fn omission_is_explicit_and_canadian_scope_cannot_name_unbound_observations() {
    fixture(|path, request, mut raw| {
        let base = path.parent().unwrap();
        raw.as_object_mut().unwrap().remove("observed_securities");
        let load = |raw: &Value| {
            let loaded = plan_loader::load_for_scoring(path, Some(base), None, 0, None).unwrap();
            super::super::load_bytes(&serde_json::to_vec(raw).unwrap(), base, loaded, request)
        };
        let (loaded, source, receipt) = load(&raw).unwrap();
        assert_eq!(source.opening.book.observed_accounts().count(), 0);
        assert_eq!(
            receipt["observed_custody"]["unbound_market_accounts"],
            json!(["roth"])
        );
        raw["canadian_policy"] = super::super::canadian::tests::declaration(&loaded, &raw);
        raw["canadian_policy"]["scopes"][0]["affiliated_observed_accounts"] = json!(["roth"]);
        assert!(load(&raw).is_err());
        raw["observed_securities"] = json!({"roth":declaration(&loaded,base)});
        let (_, source, receipt) = load(&raw).unwrap();
        assert!(source.canadian_loss_policy.is_some());
        assert_eq!(
            receipt["canadian_finalization"]["recommendation_eligible"],
            false
        );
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
