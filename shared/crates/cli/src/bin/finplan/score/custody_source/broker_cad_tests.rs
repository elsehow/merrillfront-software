use super::*;
use serde_json::json;

#[test]
fn reported_broker_cad_requires_cost_and_stays_out_of_usd_trade_funding() {
    crate::opening_trades::tests::with_native_source_fixture(|original, req, source, path| {
        let base = path.parent().unwrap();
        let mut value = tests::evidence(&original, &source, base);
        let csv = base.join("lots.csv");
        let raw = std::fs::read_to_string(&csv).unwrap();
        assert!(raw.contains("BASE_SUMMARY,2000,USD,20261002"));
        // 150 CAD at the fixture's 2/3 report FX, not 150 extra USD.
        let raw = raw.replace(
            "BASE_SUMMARY,2000,USD,20261002",
            "CAD,150,USD,20261002\nBASE_SUMMARY,2100,USD,20261002",
        );
        std::fs::write(&csv, &raw).unwrap();
        let load = || plan_loader::load_for_scoring(&path, Some(base), None, 0, None).unwrap();
        let loaded = load();
        value["household_inputs_sha256"] =
            json!(crate::score_provenance::inputs_sha256(&loaded.expanded, base).unwrap());
        let hash = super::super::output::sha256_hex(raw.as_bytes());
        value["broker_cash"]["broker"]["positions_sha256"] = json!(hash);
        for lot in value["securities"]["broker"]["lots"]
            .as_array_mut()
            .unwrap()
        {
            lot["reported_source"]["positions_sha256"] = json!(hash);
        }
        let error = load_bytes(&serde_json::to_vec(&value).unwrap(), base, loaded, &req)
            .err()
            .unwrap();
        assert!(
            error.to_string().contains("own historical cost evidence"),
            "{error}"
        );
        let owner = original.expanded.accounts.as_ref().unwrap()[0]
            .owner
            .clone();
        value["broker_cash"]["broker"]["cad"] = json!({
            "owner":owner,"reported_at":"2026-10-02", "provenance":"synthetic broker currency cost ledger",
            "units_cad":"150","cost_usd":"90", "basis_method":"consistent_pro_rata_bank_accounts",
            "treatment":"section988_investment"
        });
        let (loaded, rebound, receipt) =
            load_bytes(&serde_json::to_vec(&value).unwrap(), base, load(), &req).unwrap();
        assert_eq!(
            receipt["broker_cad_cash"]["broker"],
            value["broker_cash"]["broker"]["cad"]
        );
        let opening = portfolio::broker_cash::openings(&loaded.compiled.log)
            .unwrap()
            .remove(0);
        let cad = opening.cad.unwrap();
        assert_eq!(
            rebound
                .names
                .as_ref()
                .unwrap()
                .account(cad.account)
                .unwrap(),
            "broker_cad_cash/saved/broker"
        );
        let cost = rebound
            .opening
            .cad_cash
            .as_ref()
            .unwrap()
            .book()
            .custody(cad.account)
            .unwrap();
        assert_eq!(cost.units, Currency::<CAD>::from_f64(150.));
        assert_eq!(cost.cost, Currency::<USD>::from_f64(90.));
        assert_eq!(opening.units.to_f64_lossy(), req.cash_usd);
        let prepared = super::super::opening_trades::batch::PreparedBatch::new(
            &req,
            &loaded.compiled.log,
            req.validate(&loaded).unwrap(),
            Some(&rebound),
        )
        .unwrap();
        let arm = prepared.arm(&req.candidates[0].id).unwrap();
        let state = sim::opening_sales::initial_state(
            &arm.log,
            Some(super::super::opening_trades::date(req.as_of)),
            Some(arm.custody.as_ref().unwrap().executed().clone()),
        )
        .unwrap();
        strategy::conditional_plan::native::NativePolicy::validate_book(&state).unwrap();
        assert!((state.total_balance() - 22090.).abs() < 1e-8);
        assert_eq!(
            state
                .cad_cash_book()
                .unwrap()
                .book()
                .custody(cad.account)
                .unwrap(),
            cost
        );
        assert!(state.usd_cash_book().unwrap().custody(cad.account).is_err());
        for (field, bad) in [
            ("units_cad", json!("151")),
            ("owner", json!("unknown")),
            ("reported_at", json!("2026-10-01")),
            ("treatment", json!("unverified")),
        ] {
            let mut changed = value.clone();
            changed["broker_cash"]["broker"]["cad"][field] = bad;
            assert!(
                load_bytes(&serde_json::to_vec(&changed).unwrap(), base, load(), &req).is_err(),
                "accepted {field}"
            );
        }
        let mut unavailable = req;
        unavailable.cash_usd += 100.;
        assert!(
            unavailable.validate(&loaded).is_err(),
            "CAD is not USD trade funding"
        );
    });
}
