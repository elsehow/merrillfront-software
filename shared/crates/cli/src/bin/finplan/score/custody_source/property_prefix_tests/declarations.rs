use super::*;

fn declaration(evidence: &Value, from: &str, through: &str) -> Value {
    json!({"claim":"no_acquisitions","account":"broker",
        "properties":[evidence["securities"]["broker"]["lots"][0]["property"]["identity"]],
        "from":from,"through":through,"source":{"kind":"household_statement",
            "recorded_on":"2026-10-06","statement":"Synthetic confirmed no acquisitions in this scope."}})
}
fn shortened(report: &mut Value) {
    report["executions"][2]["trade_date"] = json!("2026-10-02");
    report["coverage"]["through_date"] = json!("2026-10-02");
}

#[test]
fn declared_suffix_completes_only_its_scope_and_preserves_original_report() {
    fixture_with_evidence(
        shortened,
        |evidence| {
            evidence["acquisition_declarations"] = json!([
                declaration(evidence, "2026-10-03", "2026-10-04"),
                declaration(evidence, "2026-10-05", "2026-10-05")
            ]);
        },
        |observed, same_day, missing| {
            let prefix = observed.prefixes.values().next().unwrap();
            assert_eq!(prefix.report.as_ref().unwrap().through, at(10, 2));
            assert_eq!(prefix.declarations.len(), 2);
            assert!(prefix.gaps.is_empty());
            assert_eq!(observed.reported.len(), 3);
            assert_eq!(
                observed
                    .acquired_property_shares()
                    .unwrap()
                    .unwrap()
                    .amount(),
                Decimal::new(1549, 1)
            );
            assert_eq!(
                same_day
                    .acquired_property_shares()
                    .unwrap()
                    .unwrap()
                    .amount(),
                Decimal::new(499, 1)
            );
            assert_eq!(missing.acquired_property_shares().unwrap(), None);
        },
    );
}

#[test]
fn declaration_does_not_fill_a_hole_or_waive_recorded_unknown_actions() {
    for action in [false, true] {
        fixture_with_evidence(
            |report| {
                shortened(report);
                if action {
                    report["corporate_actions"] = json!([{}]);
                }
            },
            |evidence| {
                evidence["acquisition_declarations"] = json!([declaration(
                    evidence,
                    if action { "2026-10-03" } else { "2026-10-04" },
                    "2026-10-05"
                )]);
            },
            |observed, _, _| {
                let prefix = observed.prefixes.values().next().unwrap();
                assert_eq!(
                    prefix.gaps,
                    vec![if action {
                        Gap::UnreconciledCorporateActions { count: 1 }
                    } else {
                        Gap::EndsBeforeCheckpoint
                    }]
                );
                assert_eq!(observed.acquired_property_shares().unwrap(), None);
            },
        );
    }
}

#[test]
fn statement_can_supply_exact_unreported_dates_without_creating_a_report() {
    fixture_with_evidence(
        shortened,
        |evidence| {
            evidence["acquisition_history"] = json!({});
            evidence["acquisition_declarations"] =
                json!([declaration(evidence, "2026-10-03", "2026-10-05")]);
        },
        |observed, same_day, _| {
            assert_eq!(observed.acquired_property_shares().unwrap(), None);
            let prefix = same_day.prefixes.values().next().unwrap();
            assert!(prefix.report.is_none());
            assert!(prefix.gaps.is_empty());
            assert_eq!(
                same_day
                    .acquired_property_shares()
                    .unwrap()
                    .unwrap()
                    .amount(),
                Decimal::new(499, 1)
            );
        },
    );
}

#[test]
fn invalid_or_contradicted_statements_are_rejected_before_execution() {
    crate::opening_trades::tests::with_native_source_fixture(|original, req, source, path| {
        let base = path.parent().unwrap();
        let mut value = super::super::tests::evidence(&original, &source, base);
        let mut report = super::super::tests::acquisition_report(&original, "broker");
        let security = report["open_positions"][0]["security"].clone();
        report["executions"].as_array_mut().unwrap().push(json!({
            "source_row":20,"trade_id":"closed-purchase","transaction_id":"closed-purchase",
            "security":security,"trade_date":"2026-10-02","signed_quantity":"2",
            "open_close":"O","buy_sell":"BUY"}));
        value["acquisition_history"] = json!({"broker":report});
        let raw = declaration(&value, "2026-10-03", "2026-10-05");
        for case in 0..9 {
            let mut changed = raw.clone();
            match case {
                0 => changed["account"] = json!("unknown"),
                1 => changed["properties"] = json!(["unknown-property"]),
                2 => changed["through"] = json!("2026-10-06"),
                3 => changed["from"] = json!("2026-10-06"),
                4 => changed["source"]["statement"] = json!(" "),
                5 => changed["source"]["recorded_on"] = json!("2026-10-04"),
                6 => changed["from"] = json!("2026-10-02"),
                7 => changed["from"] = json!("2020-01-01"),
                _ => changed["claim"] = json!("unknown"),
            }
            value["acquisition_declarations"] = json!([changed]);
            let loaded = plan_loader::load_for_scoring(&path, Some(base), None, 0, None).unwrap();
            assert!(
                load_bytes(&serde_json::to_vec(&value).unwrap(), base, loaded, &req).is_err(),
                "case {case}"
            );
        }
    });
}

#[test]
fn source_statement_is_bound_across_compilations_branches_and_archives() {
    crate::opening_trades::tests::with_native_source_fixture(|original, req, source, path| {
        let base = path.parent().unwrap();
        let mut value = super::super::tests::evidence(&original, &source, base);
        value["acquisition_declarations"] =
            json!([declaration(&value, "2026-10-03", "2026-10-05")]);
        value["canadian_policy"] = super::super::canadian::tests::declaration(&original, &value);
        let mut identities = vec![];
        let mut policy_ids = vec![];
        for pass in 0..3 {
            if pass == 2 {
                value["acquisition_declarations"][0]["source"]["statement"] =
                    json!("Revised source statement.");
            }
            let loaded = plan_loader::load_for_scoring(&path, Some(base), None, 0, None).unwrap();
            let (loaded, source, receipt) =
                load_bytes(&serde_json::to_vec(&value).unwrap(), base, loaded, &req).unwrap();
            let declared = &receipt["acquisition_history"]["household_declarations"][0];
            policy_ids.push(
                source
                    .canadian_loss_policy
                    .as_ref()
                    .unwrap()
                    .identity()
                    .to_owned(),
            );
            assert_eq!(declared["independently_verified"], false);
            assert_eq!(
                declared["source"],
                value["acquisition_declarations"][0]["source"]
            );
            let account = req.validate(&loaded).unwrap();
            let prepared =
                PreparedBatch::new(&req, &loaded.compiled.log, account, Some(&source)).unwrap();
            let arm = prepared.arm(&req.candidates[0].id).unwrap();
            let custody = arm.custody.as_ref().unwrap();
            identities.push(custody.comparison_identity().unwrap().adopted_sha256);
            let state = sim::opening_sales::initial_state(
                &arm.log,
                Some(at(10, 5)),
                Some(custody.executed().clone()),
            )
            .unwrap();
            let archive = state.archive().unwrap();
            assert_eq!(
                archive
                    .restore(state.original_acquisition_history())
                    .unwrap(),
                state
            );
            assert!(
                archive
                    .restore(Some(
                        &sim::opening_sales::history::AcquisitionHistory::default()
                    ))
                    .is_err()
            );
        }
        assert_eq!(identities[0], identities[1]);
        assert_ne!(identities[1], identities[2]);
        assert_eq!(policy_ids[0], policy_ids[1]);
        assert_ne!(policy_ids[1], policy_ids[2]);
    });
}
