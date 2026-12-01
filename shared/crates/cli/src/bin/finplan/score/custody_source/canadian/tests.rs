use super::super::{load_bytes, tests::evidence};
use super::*;
use crate::opening_trades::{batch::PreparedBatch, tests::with_native_source_fixture};

#[test]
fn sheltered_assumption_is_named_scoped_and_changes_identity() {
    let member = MemberId::from_path_local(1, 1);
    let broker = AccountId::from_path_local(2, 1);
    let roth = AccountId::from_path_local(2, 2);
    let raw = json!({"schema_version":1,"method":NORMALIZED_CLOSE_METHOD,
        "scopes":[{"source_member":"alice", "property":"A",
            "affiliated_taxable_accounts":["broker"], "affiliated_observed_accounts":["roth"],
            "from":"2020-01-01","through":"2100-12-31",
            "treatment":"ordinary_individual_taxable_capital",
            "excluded_identical_property_and_rights_absent":true,"statutory_exceptions_absent":true}]});
    let load = |value: Value| {
        let raw: Evidence = serde_json::from_value(value).unwrap();
        admit(
            Some(&raw),
            &AcquisitionHistory::default(),
            &[("alice".into(), member)].into(),
            &[("broker".into(), broker)].into(),
            &[("roth".into(), roth)].into(),
            &["A".into()].into(),
            &"a".repeat(64),
        )
    };
    let ordinary = load(raw.clone()).unwrap().1;
    let mut assumed = raw.clone();
    assumed["assumed_no_usable_basis_accounts"] = json!(["roth"]);
    let (policy, receipt) = load(assumed.clone()).unwrap();
    assert_ne!(receipt["sha256"], ordinary["sha256"]);
    assert_eq!(receipt["sha256"], policy.unwrap().identity());
    assert_eq!(receipt["assumed_no_usable_basis_accounts"], json!(["roth"]));
    assert_eq!(receipt["unverified_sheltered_basis_assumption"], true);
    assert_eq!(receipt["recommendation_eligible"], false);
    for name in ["broker", "missing"] {
        let mut bad = assumed.clone();
        bad["assumed_no_usable_basis_accounts"] = json!([name]);
        assert!(load(bad).is_err());
    }
    let mut bad = assumed.clone();
    bad["scopes"][0]["affiliated_observed_accounts"] = json!([]);
    assert!(load(bad).is_err());
    assumed["method"] = METHOD.into();
    assert!(load(assumed).is_err());
}

pub(in super::super) fn declaration(loaded: &plan_loader::LoadedPlan, source: &Value) -> Value {
    json!({"schema_version":1,"method":METHOD,"scopes":[{
        "source_member":loaded.expanded.members[0].name,
        "property":source["securities"]["broker"]["lots"][0]["property"]["identity"],
        "affiliated_taxable_accounts":source["securities"].as_object().unwrap().keys().collect::<Vec<_>>(),
        "from":"2020-01-01","through":"2100-12-31",
        "treatment":"ordinary_individual_taxable_capital",
        "excluded_identical_property_and_rights_absent":true,
        "statutory_exceptions_absent":true,
    }]})
}

#[test]
fn supplied_scope_builds_one_named_policy_for_both_native_opening_arms() {
    with_native_source_fixture(|original, req, source, path| {
        let base = path.parent().unwrap();
        let mut raw = evidence(&original, &source, base);
        raw["canadian_policy"] = declaration(&original, &raw);
        let mut prior = None;
        for _ in 0..2 {
            let loaded = plan_loader::load_for_scoring(&path, Some(base), None, 0, None).unwrap();
            let (loaded, source, receipt) =
                load_bytes(&serde_json::to_vec(&raw).unwrap(), base, loaded, &req).unwrap();
            let authority = source.canadian_loss_policy.as_ref().unwrap();
            let id = authority.identity().to_owned();
            assert_eq!(receipt["canadian_finalization"]["sha256"], id);
            assert_eq!(
                receipt["canadian_finalization"]["recommendation_eligible"],
                false
            );
            if let Some(prior) = &prior {
                assert_eq!(prior, &id)
            }
            prior = Some(id.clone());
            let prepared = PreparedBatch::new(
                &req,
                &loaded.compiled.log,
                req.validate(&loaded).unwrap(),
                Some(&source),
            )
            .unwrap();
            for name in ["hold", req.candidates[0].id.as_str()] {
                let arm = prepared.arm(name).unwrap();
                let opening = arm.custody.as_ref().unwrap();
                assert_eq!(
                    opening.adopted().canadian_loss_policy.as_deref(),
                    Some(id.as_str())
                );
                assert_eq!(
                    opening.executed().canadian_loss_policy.as_deref(),
                    Some(id.as_str())
                );
                let state = sim::opening_sales::initial_state(
                    &arm.log,
                    Some(crate::opening_trades::date(req.as_of)),
                    Some(opening.executed().clone()),
                )
                .unwrap();
                assert_eq!(
                    state.canadian_finalization_status().mode,
                    sim::portfolio_state::CanadianFinalizationMode::BoundWindowPolicy
                );
            }
        }
        for change in 0..6 {
            let mut bad = raw.clone();
            match change {
                0 => {
                    bad["canadian_policy"]["scopes"][0]["excluded_identical_property_and_rights_absent"] =
                        false.into()
                }
                1 => bad["canadian_policy"]["scopes"][0]["source_member"] = "unknown".into(),
                2 => bad["canadian_policy"]["scopes"][0]["property"] = "unknown".into(),
                3 => {
                    bad["canadian_policy"]["scopes"][0]["affiliated_taxable_accounts"] =
                        json!(["missing-account"])
                }
                4 => {
                    let scope = bad["canadian_policy"]["scopes"][0].clone();
                    bad["canadian_policy"]["scopes"]
                        .as_array_mut()
                        .unwrap()
                        .push(scope);
                }
                _ => bad["canadian_policy"]["method"] = "unverified-general-basis-rule".into(),
            }
            let loaded = plan_loader::load_for_scoring(&path, Some(base), None, 0, None).unwrap();
            assert!(load_bytes(&serde_json::to_vec(&bad).unwrap(), base, loaded, &req).is_err());
        }
    });
}

#[test]
fn assumed_timing_is_explicit_and_changes_the_bound_policy_identity() {
    with_native_source_fixture(|original, req, source, path| {
        let base = path.parent().unwrap();
        let mut raw = evidence(&original, &source, base);
        raw["canadian_policy"] = declaration(&original, &raw);
        let load = |raw: &Value| {
            let loaded = plan_loader::load_for_scoring(&path, Some(base), None, 0, None).unwrap();
            load_bytes(&serde_json::to_vec(raw).unwrap(), base, loaded, &req)
                .unwrap()
                .2
        };
        let strict = load(&raw);
        raw["canadian_policy"]["method"] = ASSUMED_CLOSE_METHOD.into();
        let assumed = load(&raw);
        assert_ne!(
            strict["canadian_finalization"]["sha256"],
            assumed["canadian_finalization"]["sha256"]
        );
        assert_eq!(
            assumed["canadian_finalization"]["unverified_timing_assumption"],
            true
        );
        assert_eq!(
            strict["canadian_finalization"]["unverified_timing_assumption"],
            false
        );
        assert_eq!(
            assumed["canadian_finalization"]["recommendation_eligible"],
            false
        );
        raw["canadian_policy"]["method"] = AFFILIATED_CLOSE_METHOD.into();
        let affiliated = load(&raw);
        assert_ne!(
            affiliated["canadian_finalization"]["sha256"],
            assumed["canadian_finalization"]["sha256"]
        );
        assert_eq!(
            affiliated["canadian_finalization"]["unverified_recipient_assumption"],
            true
        );
        assert_eq!(
            affiliated["canadian_finalization"]["unverified_timing_assumption"],
            true
        );
        assert_eq!(
            affiliated["canadian_finalization"]["recommendation_eligible"],
            false
        );
        assert_eq!(
            assumed["canadian_finalization"]["unverified_recipient_assumption"],
            false
        );
        raw["canadian_policy"]["method"] = NORMALIZED_CLOSE_METHOD.into();
        let normalized = load(&raw);
        for previous in [&strict, &assumed, &affiliated] {
            assert_ne!(
                normalized["canadian_finalization"]["sha256"],
                previous["canadian_finalization"]["sha256"]
            );
        }
        let receipt = &normalized["canadian_finalization"];
        assert_eq!(receipt["unverified_recipient_assumption"], true);
        assert_eq!(receipt["unverified_timing_assumption"], true);
        assert_eq!(receipt["recommendation_eligible"], false);
        assert_eq!(
            receipt["basis_resolution"],
            "affiliated_owners_positive_relative_weights_assumed_window_close"
        );
        raw["canadian_policy"]["method"] = CARRIED_CLOSE_METHOD.into();
        let carried = load(&raw);
        for previous in [&strict, &assumed, &affiliated, &normalized] {
            assert_ne!(
                carried["canadian_finalization"]["sha256"],
                previous["canadian_finalization"]["sha256"]
            );
            assert_eq!(
                previous["canadian_finalization"]["unverified_ownership_carry_assumption"],
                false
            );
        }
        assert_eq!(
            carried["canadian_finalization"]["unverified_ownership_carry_assumption"],
            true
        );
        assert_eq!(
            carried["canadian_finalization"]["recommendation_eligible"],
            false
        );
    });
}

#[test]
fn absent_scope_preserves_dated_evidence_for_hold_and_executed_basket() {
    with_native_source_fixture(|loaded, req, source, path| {
        let base = path.parent().unwrap();
        let raw = evidence(&loaded, &source, base);
        assert!(raw.get("canadian_policy").is_none());
        let loaded = plan_loader::load_for_scoring(&path, Some(base), None, 0, None).unwrap();
        let (loaded, source, receipt) =
            load_bytes(&serde_json::to_vec(&raw).unwrap(), base, loaded, &req).unwrap();
        assert!(source.canadian_loss_policy.is_none());
        assert_eq!(
            receipt["canadian_finalization"],
            json!({
                "mode":"window_evidence_only", "sha256":null,
                "source":"legal_scope_not_supplied", "recommendation_eligible":false
            })
        );
        let prepared = PreparedBatch::new(
            &req,
            &loaded.compiled.log,
            req.validate(&loaded).unwrap(),
            Some(&source),
        )
        .unwrap();
        for name in ["hold", req.candidates[0].id.as_str()] {
            let arm = prepared.arm(name).unwrap();
            let opening = arm.custody.as_ref().unwrap();
            let state = sim::opening_sales::initial_state(
                &arm.log,
                Some(crate::opening_trades::date(req.as_of)),
                Some(opening.executed().clone()),
            )
            .unwrap();
            let status = state.canadian_finalization_status();
            assert_eq!(
                status.mode,
                sim::portfolio_state::CanadianFinalizationMode::WindowEvidenceOnly
            );
            assert_eq!(status.policy_sha256, None);
            assert_eq!(status.unbound_opening_sales, 0);
        }
    });
}

#[test]
fn explicit_empty_scope_policy_is_bound_without_claiming_household_coverage() {
    with_native_source_fixture(|loaded, req, source, path| {
        let base = path.parent().unwrap();
        let mut raw = evidence(&loaded, &source, base);
        raw["canadian_policy"] = json!({"schema_version":1,"method":METHOD,"scopes":[]});
        let loaded = plan_loader::load_for_scoring(&path, Some(base), None, 0, None).unwrap();
        let (loaded, source, receipt) =
            load_bytes(&serde_json::to_vec(&raw).unwrap(), base, loaded, &req).unwrap();
        let id = source.canadian_loss_policy.as_ref().unwrap().identity();
        assert_eq!(receipt["canadian_finalization"]["sha256"], id);
        assert_eq!(receipt["canadian_finalization"]["declarations"], 0);
        assert_eq!(
            receipt["canadian_finalization"]["unverified_timing_assumption"],
            false
        );
        assert_eq!(
            receipt["canadian_finalization"]["recommendation_eligible"],
            false
        );
        let prepared = PreparedBatch::new(
            &req,
            &loaded.compiled.log,
            req.validate(&loaded).unwrap(),
            Some(&source),
        )
        .unwrap();
        for name in ["hold", req.candidates[0].id.as_str()] {
            let arm = prepared.arm(name).unwrap();
            assert_eq!(
                arm.custody
                    .as_ref()
                    .unwrap()
                    .executed()
                    .canadian_loss_policy
                    .as_deref(),
                Some(id)
            );
        }
    });
}
