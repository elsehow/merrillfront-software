use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::process::Command;

fn packet() -> Value {
    let provenance: serde_json::Map<String, Value> = [
        "engine",
        "household",
        "worlds",
        "scoring",
        "accounting",
        "decision",
        "source",
    ]
    .into_iter()
    .map(|k| (k.into(), json!("a".repeat(64))))
    .collect();
    let rows: Vec<_> = (0..3)
        .map(|id| {
            json!({"world_id":id,"lifespan_months":1,
        "goal_scores":{"travel":0.5},"essential_shortfall_usd":0.0,"estate_pv_usd":100.0,
        "details":{"essential_periods":[{"month":0,"need_usd":100.0,"shortfall_usd":0.0}]}})
        })
        .collect();
    json!({"schema_version":1,"kind":"paired_plan_outcomes","sample_status":"synthetic",
        "accounting":{"numeraire":"real_usd","scope":"synthetic"},
        "goals":[{"id":"travel","score_definition":"cost coverage","authored_context":{"priority":1}}],
        "arms":[{"id":"baseline","provenance":provenance,"outcomes":rows},{"id":"candidate","provenance":provenance,"outcomes":rows}]})
}

fn profile() -> Value {
    json!({"schema_version":1,"kind":"goal-attainment-crra-v1","id":"synthetic-cli","respondent":"synthetic",
        "review_status":"draft","review_source":"","rra":0.79,"rra_source":"synthetic setting",
        "bindings":{"household":"a".repeat(64),"scoring":"a".repeat(64),"accounting":"a".repeat(64)},
        "essentials":{"mapping":"lifetime_need_coverage_v1","interpretation":"synthetic coverage","weight":10.0},
        "goals":[{"id":"travel","priority":1,"score_definition":"cost coverage","interpretation":"synthetic travel benefit","weight":1.0}]})
}

#[test]
fn cli_evaluates_native_scorer_retains_bytes_and_reports_draft_status() {
    let tmp = tempfile::tempdir().unwrap();
    let input = tmp.path().join("outcomes.json");
    let pref = tmp.path().join("profile.json");
    let mut p = packet();
    p["arms"][1]["outcomes"][0]["goal_scores"]["travel"] = json!(0.8);
    let bytes = serde_json::to_vec(&p).unwrap();
    std::fs::write(&input, &bytes).unwrap();
    std::fs::write(&pref, serde_json::to_vec(&profile()).unwrap()).unwrap();
    let sha = format!("{:x}", Sha256::digest(&bytes));
    let result = Command::new(env!("CARGO_BIN_EXE_finplan"))
        .args([
            "goal-compare",
            "--reference",
            "baseline",
            "--candidate",
            "candidate",
            "--input",
        ])
        .arg(&input)
        .arg("--profile")
        .arg(&pref)
        .args(["--expected-input-sha256", &sha])
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let out: Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(out["kind"], "native_goal_utility_pair_comparison");
    assert_eq!(out["status"], "pending_preference_review");
    assert!(out["comparison"]["mean_delta_utility"].as_f64().unwrap() > 0.0);
    assert!(out["preferred"].is_null());
    assert_eq!(out["expected_input_hash_verified"], true);
    assert_eq!(out["input_file_sha256"], sha);
    assert_eq!(std::fs::read(&input).unwrap(), bytes);
}

#[test]
fn cli_reports_missing_preferences_and_details_without_inventing_a_profile() {
    let tmp = tempfile::tempdir().unwrap();
    let input = tmp.path().join("outcomes.json");
    let mut p = packet();
    for a in p["arms"].as_array_mut().unwrap() {
        for r in a["outcomes"].as_array_mut().unwrap() {
            r["details"]["essential_periods"] = Value::Null;
        }
    }
    std::fs::write(&input, serde_json::to_vec(&p).unwrap()).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_finplan"))
        .args([
            "goal-compare",
            "--reference",
            "baseline",
            "--candidate",
            "candidate",
            "--input",
        ])
        .arg(&input)
        .output()
        .unwrap();
    assert!(out.status.success());
    let out: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(out["status"], "insufficient_inputs");
    assert_eq!(
        out["missing_capabilities"]["essential_periods_with_need"],
        6
    );
    assert_eq!(
        out["missing_preferences"],
        json!(["explicit_preference_profile"])
    );
    assert!(out["comparison"].is_null());
}

#[test]
fn cli_rejects_wrong_file_hash_and_unknown_estate_preference_field() {
    let tmp = tempfile::tempdir().unwrap();
    let input = tmp.path().join("outcomes.json");
    let pref = tmp.path().join("profile.json");
    std::fs::write(&input, serde_json::to_vec(&packet()).unwrap()).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_finplan"))
        .args([
            "goal-compare",
            "--reference",
            "baseline",
            "--candidate",
            "candidate",
            "--input",
        ])
        .arg(&input)
        .args(["--expected-input-sha256", &"0".repeat(64)])
        .output()
        .unwrap();
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("file hash differs"));
    let mut p = profile();
    p["estate_weight"] = json!(1.0);
    std::fs::write(&pref, serde_json::to_vec(&p).unwrap()).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_finplan"))
        .args([
            "goal-compare",
            "--reference",
            "baseline",
            "--candidate",
            "candidate",
            "--input",
        ])
        .arg(&input)
        .arg("--profile")
        .arg(&pref)
        .output()
        .unwrap();
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("unknown field"));
}

#[test]
fn cli_uses_monthly_product_instead_of_native_binary_housing() {
    let tmp = tempfile::tempdir().unwrap();
    let input = tmp.path().join("outcomes.json");
    let pref = tmp.path().join("profile.json");
    let mut p = packet();
    p["goals"].as_array_mut().unwrap().push(json!({"id":"family_grade_r1","score_definition":"old binary housing","authored_context":{"priority":2}}));
    for (i, arm) in p["arms"].as_array_mut().unwrap().iter_mut().enumerate() {
        for row in arm["outcomes"].as_array_mut().unwrap() {
            row["goal_scores"]["family_grade_r1"] = json!(0.);
            row["housing_periods"] = json!([{"month":0,"phase":"family","home":{"bedrooms":if i == 0 {3} else {4},"niceness_percentile":if i == 0 {80} else {50}},"funded":true}]);
        }
    }
    let mut pr = profile();
    pr["schema_version"] = json!(2);
    pr["housing"] = json!([{"phase":"family","goal":"family_housing_quality","start_month":0,"end_month":1,"target":{"bedrooms":5,"niceness_percentile":80},"replaces":["family_grade_r1"]}]);
    pr["goals"].as_array_mut().unwrap().push(json!({"id":"family_housing_quality","priority":2,"score_definition":"bedrooms-times-niceness-monthly-v1","interpretation":"synthetic housing quality","weight":1.}));
    std::fs::write(&input, serde_json::to_vec(&p).unwrap()).unwrap();
    std::fs::write(&pref, serde_json::to_vec(&pr).unwrap()).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_finplan"))
        .args([
            "goal-compare",
            "--reference",
            "baseline",
            "--candidate",
            "candidate",
            "--input",
        ])
        .arg(&input)
        .arg("--profile")
        .arg(&pref)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let out: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(
        out["path_utilities"][0]["reference"]["attainment"]["family_housing_quality"],
        0.6
    );
    assert_eq!(
        out["path_utilities"][0]["candidate"]["attainment"]["family_housing_quality"],
        0.5
    );
    assert!(out["comparison"]["mean_delta_utility"].as_f64().unwrap() < 0.);
    assert!(
        out["path_utilities"][0]["candidate"]["attainment"]
            .get("family_grade_r1")
            .is_none()
    );
}

#[test]
fn cli_gated_funding_mapping_never_substitutes_a_utility_gain_for_essential_evidence() {
    let tmp = tempfile::tempdir().unwrap();
    let input = tmp.path().join("outcomes.json");
    let pref = tmp.path().join("profile.json");
    let mut p = packet();
    let mut pr = profile();
    pr["schema_version"] = json!(3);
    pr["essentials"]["weight"] = Value::Null;
    pr["admissibility"] = json!({"event":"any_lived_month_positive_shortfall_v1", "max_failure_probability":0.00001,
        "sampling_alpha":0.05,"source":"provisional model-risk cutoff; synthetic CLI check"});
    pr["spending"] = json!(["travel"]);
    pr["goals"][0]["score_definition"] = json!("delivered-planned-funding-v1");
    for (i, arm) in p["arms"].as_array_mut().unwrap().iter_mut().enumerate() {
        for row in arm["outcomes"].as_array_mut().unwrap() {
            row["goal_scores"]["travel"] = json!(0.);
            row["goal_funding_by_year"] = json!([{"goal":"travel","unit":"real_usd","overlapping_credit":false,
                "years":[{"year":2026,"funded":if i==0 {50.} else {100.},"planned":100.}]}]);
        }
    }
    std::fs::write(&input, serde_json::to_vec(&p).unwrap()).unwrap();
    std::fs::write(&pref, serde_json::to_vec(&pr).unwrap()).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_finplan"))
        .args([
            "goal-compare",
            "--reference",
            "baseline",
            "--candidate",
            "candidate",
            "--input",
        ])
        .arg(&input)
        .arg("--profile")
        .arg(&pref)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let out: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(
        out["path_utilities"][0]["reference"]["attainment"]["travel"],
        0.5
    );
    assert_eq!(out["path_utilities"][0]["candidate"]["utility"], 1.);
    assert!(out["normalized_weights"].get("__essentials__").is_none());
    assert_eq!(
        out["essentials_admissibility"]["candidate"]["status"],
        "insufficient_evidence"
    );
    assert_eq!(out["selection_reason"], "essentials_evidence_unresolved");
    assert!(out["preferred"].is_null() && out["conditional_preferred"].is_null());
}
