use scoring::goal_utility::{
    ESSENTIAL_MAPPING, FRAMEWORK, Profile, ReviewStatus,
    packet::{self, Options},
};
use serde_json::{Value, json};
use std::collections::BTreeMap;

fn profile() -> Profile {
    serde_json::from_value(json!({
        "schema_version":1,"kind":FRAMEWORK,"id":"synthetic-test-v1","respondent":"synthetic",
        "review_status":"draft","review_source":"","rra":0.79,"rra_source":"synthetic fixture, not household calibration",
        "bindings":{"household":"a".repeat(64),"scoring":"a".repeat(64),"accounting":"a".repeat(64)},
        "essentials":{"mapping":ESSENTIAL_MAPPING,"interpretation":"synthetic lifetime essential coverage","weight":100.0},
        "goals":[
            {"id":"senior","priority":1,"score_definition":"synthetic attainment","interpretation":"synthetic senior benefit","weight":100.0},
            {"id":"junior","priority":2,"score_definition":"synthetic attainment","interpretation":"synthetic junior benefit","weight":10.0}]
    })).unwrap()
}

fn scores(s: f64, j: f64) -> BTreeMap<String, f64> {
    BTreeMap::from([("senior".into(), s), ("junior".into(), j)])
}

fn packet(n: u64) -> Value {
    let goals = json!([
        {"id":"senior","label":"Senior","score_definition":"synthetic attainment","authored_context":{"priority":1}},
        {"id":"junior","label":"Junior","score_definition":"synthetic attainment","authored_context":{"priority":2}}]);
    let rows: Vec<_> = (0..n).map(|world| json!({"world_id":world,"lifespan_months":2,
        "goal_scores":{"senior":0.5,"junior":0.2},"goal_funded_usd":{"senior":50.0,"junior":20.0},
        "spending_pv_usd":1000.0,"estate_pv_usd":500.0,"essential_shortfall_usd":0.0,
        "details":{"essential_periods":[{"month":0,"need_usd":50.0,"shortfall_usd":0.0},{"month":1,"need_usd":50.0,"shortfall_usd":0.0}],
            "goal_periods":null,"spending_periods":null,"tax_periods":null}})).collect();
    let provenance: BTreeMap<_, _> = [
        "engine",
        "household",
        "worlds",
        "scoring",
        "accounting",
        "decision",
        "source",
    ]
    .into_iter()
    .map(|k| (k, "a".repeat(64)))
    .collect();
    json!({"schema_version":1,"kind":"paired_plan_outcomes","content_sha256":"b".repeat(64),
        "sample_status":"synthetic","accounting":{"numeraire":"real_usd","scope":"synthetic_test"},"goals":goals,
        "arms":[{"id":"baseline","provenance":provenance,"outcomes":rows},
                {"id":"candidate","provenance":provenance,"outcomes":rows}]})
}

fn options() -> Options {
    Options {
        family_pairs: 1,
        utility_error_bound: Some(0.0),
    }
}
fn compare(p: &Value, prefs: &Profile) -> Value {
    packet::compare(p, "baseline", "candidate", Some(prefs), options()).unwrap()
}

#[test]
fn analytic_endpoints_monotonicity_and_normalized_weights() {
    let s = profile().compile().unwrap();
    assert_eq!(s.score(&scores(0.0, 0.0), 0.0).unwrap().utility, 0.0);
    assert_eq!(s.score(&scores(1.0, 1.0), 1.0).unwrap().utility, 1.0);
    for i in 0..10 {
        let x = i as f64 / 10.0;
        let a = s.score(&scores(x, 0.3), 0.7).unwrap();
        let b = s.score(&scores(x + 0.1, 0.3), 0.7).unwrap();
        assert!(b.utility > a.utility);
        assert!(s.score(&scores(x, 0.4), 0.7).unwrap().utility > a.utility);
        assert!(s.score(&scores(x, 0.3), 0.8).unwrap().utility > a.utility);
        let expected = ((100.0 * 0.7 + 100.0 * x + 10.0 * 0.3) / 210.0).powf(0.21);
        assert!((a.utility - expected).abs() < 1e-14);
    }
    let mut linear = profile();
    linear.rra = 0.0;
    assert!(
        (linear
            .compile()
            .unwrap()
            .score(&scores(0.5, 0.0), 1.0)
            .unwrap()
            .utility
            - 150.0 / 210.0)
            .abs()
            < 1e-15
    );
}

#[test]
fn both_answered_elicitation_cards_hold_by_exact_probability_enumeration() {
    // Existing illustrative bridge weights, not elicited named-goal weights.
    let s = profile().compile().unwrap();
    let u = |e, a, b| s.score(&scores(a, b), e).unwrap().utility;
    let a = 0.9 * u(1.0, 1.0, 1.0) + 0.1 * u(1.0, 0.0, 1.0);
    let b = 0.901 * u(1.0, 1.0, 0.0) + 0.099 * u(1.0, 0.0, 0.0);
    assert!(a > b);
    let safe_half = u(1.0, 0.5, 0.0);
    let rare_loss = 0.99999 * u(1.0, 1.0, 0.0) + 0.00001 * u(0.0, 1.0, 0.0);
    assert!(rare_loss > safe_half);
    // The unanswered 90->95% card intentionally has no asserted preference.
}

#[test]
fn per_path_curvature_sees_joint_losses_and_preserves_distribution_mixtures() {
    let s = profile().compile().unwrap();
    let u = |a, b| s.score(&scores(a, b), 1.0).unwrap().utility;
    let concentrated = 0.5 * u(1.0, 1.0) + 0.5 * u(0.0, 0.0);
    let separated = 0.5 * u(1.0, 0.0) + 0.5 * u(0.0, 1.0);
    assert!(separated > concentrated);
    assert!(u(0.5, 0.5) > concentrated);
    let mixed =
        0.125 * u(1.0, 1.0) + 0.125 * u(0.0, 0.0) + 0.375 * u(1.0, 0.0) + 0.375 * u(0.0, 1.0);
    assert!((mixed - (0.25 * concentrated + 0.75 * separated)).abs() < 1e-15);
}

#[test]
fn goal_order_and_weight_scale_do_not_change_utility() {
    let p = profile();
    let x = p.compile().unwrap().score(&scores(0.4, 0.7), 0.8).unwrap();
    let mut q = p.clone();
    q.goals.reverse();
    assert_eq!(
        serde_json::to_value(&x).unwrap(),
        serde_json::to_value(q.compile().unwrap().score(&scores(0.4, 0.7), 0.8).unwrap()).unwrap()
    );
    q.essentials.weight = Some(1e300);
    for g in &mut q.goals {
        g.weight = Some(g.weight.unwrap() * 1e298);
    }
    assert!(
        (q.compile()
            .unwrap()
            .score(&scores(0.4, 0.7), 0.8)
            .unwrap()
            .utility
            - x.utility)
            .abs()
            < 1e-14
    );
}

#[test]
fn invalid_rra_weights_and_unknown_semantics_are_not_repaired() {
    for rra in [-0.1, 1.0, 2.0, f64::NAN, f64::INFINITY] {
        let mut p = profile();
        p.rra = rra;
        assert!(p.compile().is_err());
    }
    for w in [0.0, -1.0, f64::NAN, f64::INFINITY] {
        let mut p = profile();
        p.goals[0].weight = Some(w);
        assert!(p.compile().is_err());
    }
    let mut p = profile();
    p.goals[0].weight = None;
    assert!(p.compile().is_err());
    let mut p = profile();
    p.goals[1].weight = Some(101.0);
    assert!(p.compile().is_err());
    let mut p = profile();
    p.goals[1] = p.goals[0].clone();
    assert!(p.compile().is_err());
    let mut p = profile();
    p.essentials.mapping = "zero_any_breached_path".into();
    assert!(p.compile().is_err());
    let mut p = profile();
    p.goals[0].interpretation.clear();
    assert!(p.compile().is_err());
    let s = profile().compile().unwrap();
    assert!(s.score(&scores(1.01, 0.0), 1.0).is_err());
    assert!(s.score(&BTreeMap::new(), 1.0).is_err());
}

#[test]
fn native_threshold_and_divisible_measurements_remain_distinct() {
    use scoring::{GoalUnit, PeriodFunding};
    let threshold = GoalUnit::FractionOfClaimantsCleared {
        clear_threshold: 0.95,
        claimants: 1,
    };
    let divided = GoalUnit::FractionOfCostFunded;
    let at = |funded| {
        [PeriodFunding {
            funded,
            planned: 100.0,
            claimant: Some(0),
        }]
    };
    let s = profile().compile().unwrap();
    let u = |f| {
        s.score(
            &scores(threshold.score_path(&at(f)), divided.score_path(&at(f))),
            1.0,
        )
        .unwrap()
        .utility
    };
    assert!(u(94.0) > u(0.0)); // divisible junior improves before senior clears
    assert!(u(95.0) > u(94.0));
    assert_eq!(threshold.score_path(&at(94.0)), 0.0);
    assert_eq!(threshold.score_path(&at(95.0)), 1.0);
    let split = [PeriodFunding {
        funded: 47.5,
        planned: 50.0,
        claimant: Some(0),
    }; 2];
    assert_eq!(
        threshold.score_path(&split),
        threshold.score_path(&at(95.0))
    );
}

#[test]
fn paired_explanations_estate_invariance_and_no_sampled_equality_certificate() {
    let mut p = packet(3);
    let original = p.clone();
    for row in p["arms"][1]["outcomes"].as_array_mut().unwrap() {
        row["estate_pv_usd"] = json!(1e15);
        row["spending_pv_usd"] = json!(1e12);
    }
    let result = compare(&p, &profile());
    assert_eq!(result["comparison"]["mean_delta_utility"], 0.0);
    assert_eq!(result["comparison"]["unchanged_worlds"], 3);
    assert_eq!(result["comparison"]["structural_equality_certified"], false);
    assert!(
        result["comparison"]["bounded_sampling_interval"][1]
            .as_f64()
            .unwrap()
            > 0.0
    );
    assert_eq!(
        result["path_utilities"],
        compare(&original, &profile())["path_utilities"]
    );
    assert_eq!(result["execution_authority"], false);
    assert_eq!(result["recommendation_eligible"], false);
    assert_eq!(p["arms"][0], original["arms"][0]);
}

#[test]
fn missing_outcomes_and_preferences_are_reported_together_without_fallback() {
    let mut p = packet(3);
    for arm in p["arms"].as_array_mut().unwrap() {
        for row in arm["outcomes"].as_array_mut().unwrap() {
            row["details"]["essential_periods"] = Value::Null;
        }
    }
    let result = packet::compare(&p, "baseline", "candidate", None, options()).unwrap();
    assert_eq!(result["status"], "insufficient_inputs");
    assert_eq!(
        result["missing_capabilities"]["essential_periods_with_need"],
        6
    );
    assert_eq!(
        result["missing_preferences"],
        json!(["explicit_preference_profile"])
    );
    assert!(result["comparison"].is_null());
    assert!(result["preferred"].is_null());
    let mut prefs = profile();
    prefs.goals[0].weight = None;
    let result = compare(&packet(3), &prefs);
    assert_eq!(result["missing_preferences"], json!(["senior.weight"]));
    assert!(result["path_utilities"].is_null());
}

#[test]
fn empty_partial_duplicate_or_nonreconciling_essentials_fail_closed() {
    for change in 0..6 {
        let mut p = packet(3);
        let r = &mut p["arms"][1]["outcomes"][0];
        match change {
            0 => r["details"]["essential_periods"] = json!([]),
            1 => r["details"]["essential_periods"][1]["month"] = json!(0),
            2 => r["details"]["essential_periods"][0]["shortfall_usd"] = json!(51),
            3 => r["essential_shortfall_usd"] = json!(10),
            4 => r["details"]["essential_periods"][1]["month"] = json!(2),
            _ => r["details"]["essential_periods"][0]["need_usd"] = json!(-1),
        }
        assert!(
            packet::compare(&p, "baseline", "candidate", Some(&profile()), options()).is_err(),
            "case {change}"
        );
    }
}

#[test]
fn essential_severity_and_the_declared_time_indifference_are_visible() {
    let mut p = packet(3);
    for arm in p["arms"].as_array_mut().unwrap() {
        for row in arm["outcomes"].as_array_mut().unwrap() {
            row["details"]["essential_periods"][0]["shortfall_usd"] = json!(10.0);
            row["essential_shortfall_usd"] = json!(10.0);
        }
    }
    p["arms"][1]["outcomes"][0]["details"]["essential_periods"][0]["shortfall_usd"] = json!(5.0);
    p["arms"][1]["outcomes"][0]["details"]["essential_periods"][1]["shortfall_usd"] = json!(5.0);
    assert_eq!(
        compare(&p, &profile())["comparison"]["mean_delta_utility"],
        0.0
    );
    p["arms"][1]["outcomes"][0]["details"]["essential_periods"][1]["shortfall_usd"] = json!(0.0);
    p["arms"][1]["outcomes"][0]["essential_shortfall_usd"] = json!(5.0);
    let result = compare(&p, &profile());
    assert!(result["comparison"]["mean_delta_utility"].as_f64().unwrap() > 0.0);
    assert!(
        result["goal_changes"]["__essentials__"]["mean_attainment_delta"]
            .as_f64()
            .unwrap()
            > 0.0
    );
}

#[test]
fn mismatched_meanings_bindings_worlds_and_lifetimes_are_rejected() {
    for change in 0..7 {
        let mut p = packet(3);
        match change {
            0 => p["arms"][1]["provenance"]["household"] = json!("f".repeat(64)),
            1 => p["arms"][1]["outcomes"][1]["world_id"] = json!(0),
            2 => p["arms"][1]["outcomes"][1]["world_id"] = json!(99),
            3 => p["arms"][1]["outcomes"][1]["lifespan_months"] = json!(1),
            4 => p["goals"][0]["score_definition"] = json!("different threshold"),
            5 => p["goals"][0]["authored_context"]["priority"] = json!(4),
            _ => p["accounting"]["numeraire"] = json!("nominal_cad"),
        }
        assert!(
            packet::compare(&p, "baseline", "candidate", Some(&profile()), options()).is_err(),
            "case {change}"
        );
    }
    let mut prefs = profile();
    prefs.bindings.insert("household".into(), "f".repeat(64));
    assert!(packet::compare(&packet(3), "baseline", "candidate", Some(&prefs), options()).is_err());
}

#[test]
fn matching_uses_world_ids_and_arm_swap_negates_deltas() {
    let mut p = packet(3);
    p["arms"][1]["outcomes"][1]["goal_scores"]["senior"] = json!(0.8);
    let prefs = profile();
    let ab = compare(&p, &prefs);
    p["arms"][1]["outcomes"].as_array_mut().unwrap().reverse();
    assert_eq!(ab, compare(&p, &prefs));
    let ba = packet::compare(&p, "candidate", "baseline", Some(&prefs), options()).unwrap();
    assert_eq!(
        ab["comparison"]["mean_delta_utility"].as_f64().unwrap(),
        -ba["comparison"]["mean_delta_utility"].as_f64().unwrap()
    );
    assert_eq!(ab["comparison"]["paired_se"], ba["comparison"]["paired_se"]);
    let p0 = &ab["path_utilities"][1];
    let sum: f64 = p0["candidate"]["weighted_attainment"]
        .as_object()
        .unwrap()
        .values()
        .map(|x| x.as_f64().unwrap())
        .sum();
    assert!((sum - p0["candidate"]["aggregate_attainment"].as_f64().unwrap()).abs() < 1e-15);
}

#[test]
fn draft_and_unknown_numerical_error_do_not_produce_a_personal_winner() {
    let mut p = packet(1000);
    for r in p["arms"][1]["outcomes"].as_array_mut().unwrap() {
        r["goal_scores"]["senior"] = json!(1.0);
    }
    let prefs = profile();
    let draft = compare(&p, &prefs);
    assert_eq!(draft["comparison"]["conditional_direction"], 1);
    assert!(draft["preferred"].is_null());
    let mut prefs = prefs;
    prefs.review_status = ReviewStatus::Reviewed;
    prefs.review_source = "synthetic test only".into();
    assert_eq!(compare(&p, &prefs)["preferred"], "candidate");
    let unknown = packet::compare(
        &p,
        "baseline",
        "candidate",
        Some(&prefs),
        Options {
            family_pairs: 1,
            utility_error_bound: None,
        },
    )
    .unwrap();
    assert!(unknown["preferred"].is_null());
    let wide = packet::compare(
        &p,
        "baseline",
        "candidate",
        Some(&prefs),
        Options {
            family_pairs: 1,
            utility_error_bound: Some(0.5),
        },
    )
    .unwrap();
    assert!(wide["preferred"].is_null());
    let family = packet::compare(
        &p,
        "baseline",
        "candidate",
        Some(&prefs),
        Options {
            family_pairs: 10,
            utility_error_bound: Some(0.0),
        },
    )
    .unwrap();
    assert!(
        family["comparison"]["bounded_sampling_interval"][0]
            .as_f64()
            .unwrap()
            < draft["comparison"]["bounded_sampling_interval"][0]
                .as_f64()
                .unwrap()
    );
}

#[test]
fn tiny_deltas_are_antisymmetric_without_a_preference_epsilon() {
    let s = profile().compile().unwrap();
    let a = s.score(&scores(0.5, 0.2), 1.0).unwrap();
    let b = s.score(&scores(0.5 + 1e-12, 0.2), 1.0).unwrap();
    assert!(s.delta(&a, &b) > 0.0);
    assert_eq!(s.delta(&a, &b), -s.delta(&b, &a));
    assert!((s.delta(&a, &b) - (b.utility - a.utility)).abs() < 2e-16);
}

fn housing_fixture() -> (Value, Profile) {
    use scoring::goal_utility::housing::{Home, MAPPING, Phase};
    let mut p = packet(2);
    p["goals"][0]["id"] = json!("family_grade_r1");
    let mut extra = p["goals"][0].clone();
    extra["id"] = json!("family_grade_r2");
    p["goals"].as_array_mut().unwrap().push(extra);
    for arm in p["arms"].as_array_mut().unwrap() {
        for row in arm["outcomes"].as_array_mut().unwrap() {
            for key in ["goal_scores", "goal_funded_usd"] {
                let vector = row[key].as_object_mut().unwrap();
                vector.remove("senior");
                vector.insert("family_grade_r1".into(), json!(0.));
                vector.insert("family_grade_r2".into(), json!(0.));
            }
            row["housing_periods"] = json!([
                {"month":0,"phase":"family","home":{"bedrooms":4,"niceness_percentile":80},"funded":true},
                {"month":1,"phase":"family","home":{"bedrooms":3,"niceness_percentile":80},"funded":true}]);
        }
    }
    let mut prefs = profile();
    prefs.schema_version = 2;
    prefs.goals[0].id = "family_housing_quality".into();
    prefs.goals[0].score_definition = MAPPING.into();
    prefs.housing = vec![Phase {
        phase: "family".into(),
        goal: "family_housing_quality".into(),
        start_month: 0,
        end_month: 2,
        target: Home {
            bedrooms: 4,
            niceness_percentile: 80,
        },
        replaces: vec!["family_grade_r1".into(), "family_grade_r2".into()],
    }];
    (p, prefs)
}

#[test]
fn housing_replaces_binary_grades_and_explains_native_months() {
    let (mut p, prefs) = housing_fixture();
    // Both binary grade vectors are zero; the actual smaller home still has
    // value, and a longer downsize changes utility rather than staying zero.
    for row in p["arms"][1]["outcomes"].as_array_mut().unwrap() {
        row["housing_periods"][0]["home"]["bedrooms"] = json!(3);
    }
    let result = compare(&p, &prefs);
    let path = &result["path_utilities"][0];
    assert_eq!(
        path["reference"]["attainment"]["family_housing_quality"],
        0.875
    );
    assert_eq!(
        path["candidate"]["attainment"]["family_housing_quality"],
        0.75
    );
    assert!(path["delta_utility"].as_f64().unwrap() < 0.);
    assert!(
        path["reference"]["attainment"]
            .get("family_grade_r1")
            .is_none()
    );
    assert_eq!(path["reference"]["attainment"]["junior"], 0.2);
    assert_eq!(
        path["housing"]["reference"]["family_housing_quality"]["months"][1]["actual_quality"],
        240.
    );
    // Row order, numerical rung ordering and residual estate do not determine
    // quality. Changing native grade results cannot award duplicate utility.
    let original = result["comparison"]["mean_delta_utility"].clone();
    for arm in p["arms"].as_array_mut().unwrap() {
        for row in arm["outcomes"].as_array_mut().unwrap() {
            row["goal_scores"]["family_grade_r1"] = json!(1.);
            row["housing_periods"].as_array_mut().unwrap().reverse();
        }
    }
    assert_eq!(
        compare(&p, &prefs)["comparison"]["mean_delta_utility"],
        original
    );
}

#[test]
fn housing_mapping_is_versioned_complete_and_cannot_double_count() {
    let (p, prefs) = housing_fixture();
    let mut bad = prefs.clone();
    bad.schema_version = 1;
    assert!(bad.validate().is_err());
    let mut bad = prefs.clone();
    bad.goals.push(scoring::goal_utility::GoalPreference {
        id: "family_grade_r1".into(),
        priority: 1,
        score_definition: "old".into(),
        interpretation: "duplicate reward".into(),
        weight: Some(100.),
    });
    assert!(bad.validate().is_err());
    let mut bad = prefs.clone();
    bad.housing[0].replaces.pop();
    assert!(packet::compare(&p, "baseline", "candidate", Some(&bad), options()).is_err());
    let mut bad = prefs.clone();
    bad.housing[0].replaces = vec!["family_own".into()];
    assert!(bad.validate().is_err());
    let mut bad = prefs.clone();
    bad.housing[0].target.niceness_percentile = 0;
    assert!(bad.validate().is_err());
    let mut absent = p.clone();
    absent["arms"][0]["outcomes"][0]["housing_periods"] = Value::Null;
    let mut unanswered = prefs.clone();
    unanswered.goals[0].weight = None;
    let result = compare(&absent, &unanswered);
    assert_eq!(result["missing_capabilities"]["housing_periods"], 1);
    assert_eq!(
        result["missing_preferences"],
        json!(["family_housing_quality.weight"])
    );
    assert!(result["comparison"].is_null());
    let mut malformed = p.clone();
    malformed["arms"][0]["outcomes"][0]["housing_periods"]
        .as_array_mut()
        .unwrap()
        .pop();
    assert!(packet::compare(&malformed, "baseline", "candidate", Some(&prefs), options()).is_err());
    malformed = p.clone();
    malformed["arms"][0]["outcomes"][0]["housing_periods"][0]["phase"] = json!("empty_nest");
    assert!(packet::compare(&malformed, "baseline", "candidate", Some(&prefs), options()).is_err());
}

fn gated_fixture(n: u64) -> (Value, Profile) {
    use scoring::goal_utility::{admissibility, funding};
    let mut p = packet(n);
    let mut prefs = profile();
    prefs.schema_version = 3;
    prefs.essentials.weight = None;
    prefs.admissibility = Some(admissibility::Policy {
        event: admissibility::EVENT.into(),
        max_failure_probability: 0.25,
        sampling_alpha: 0.05,
        source: "synthetic loose cutoff tests wiring, not household tolerance".into(),
    });
    prefs.spending = vec!["senior".into(), "junior".into()];
    for g in &mut prefs.goals {
        g.score_definition = funding::MAPPING.into();
    }
    prefs.apply_priority_gradient(0.5).unwrap();
    for arm in p["arms"].as_array_mut().unwrap() {
        for row in arm["outcomes"].as_array_mut().unwrap() {
            row["goal_funding_by_year"] = json!([
                {"goal":"senior","unit":"real_usd","overlapping_credit":false,"years":[{"year":2026,"funded":98.,"planned":100.}]},
                {"goal":"junior","unit":"real_usd","overlapping_credit":false,"years":[{"year":2026,"funded":0.,"planned":100.}]}]);
            row["goal_scores"] = json!({"senior":0.,"junior":0.});
        }
    }
    (p, prefs)
}

#[test]
fn funding_percentage_uses_delivered_dollars_and_gate_removes_essential_utility() {
    let (p, prefs) = gated_fixture(200);
    let out = compare(&p, &prefs);
    let path = &out["path_utilities"][0]["reference"];
    assert_eq!(path["attainment"]["senior"], 0.98);
    assert!(path["attainment"].get("__essentials__").is_none());
    assert!((path["utility"].as_f64().unwrap() - (0.98_f64 / 1.5).powf(0.21)).abs() < 1e-14);
    assert_eq!(
        out["essentials_admissibility"]["reference"]["status"],
        "admissible"
    );
    let scorer = prefs.compile().unwrap();
    assert_eq!(
        scorer.score(&scores(0.98, 0.), 1.).unwrap().utility,
        scorer.score(&scores(0.98, 0.), 0.).unwrap().utility
    );
    // Changing old threshold score or estate is scoring-inert in v3.
    let mut changed = p.clone();
    for arm in changed["arms"].as_array_mut().unwrap() {
        for row in arm["outcomes"].as_array_mut().unwrap() {
            row["goal_scores"]["senior"] = json!(1.);
            row["estate_pv_usd"] = json!(1e12);
        }
    }
    assert_eq!(
        compare(&changed, &prefs)["path_utilities"],
        out["path_utilities"]
    );
    let mut missing_weight = prefs.clone();
    missing_weight.goals[0].weight = None;
    let incomplete = compare(&p, &missing_weight);
    assert_eq!(
        incomplete["essentials_admissibility"]["reference"]["status"],
        "admissible"
    );
    assert!(incomplete["comparison"].is_null());
}

#[test]
fn essentials_veto_improvements_and_can_prefer_admissible_lower_utility() {
    let (mut p, prefs) = gated_fixture(512);
    for row in p["arms"][1]["outcomes"].as_array_mut().unwrap() {
        row["goal_funding_by_year"][0]["years"][0]["funded"] = json!(100.);
        row["goal_funding_by_year"][1]["years"][0]["funded"] = json!(100.);
    }
    let gain = compare(&p, &prefs);
    assert_eq!(gain["conditional_preferred"], "candidate");
    assert!(gain["preferred"].is_null()); // Draft never becomes household authority.
    for row in p["arms"][1]["outcomes"].as_array_mut().unwrap() {
        row["details"]["essential_periods"][0]["shortfall_usd"] = json!(1.);
        row["essential_shortfall_usd"] = json!(1.);
    }
    let fail = compare(&p, &prefs);
    assert!(fail["comparison"]["mean_delta_utility"].as_f64().unwrap() > 0.);
    assert_eq!(fail["conditional_preferred"], "baseline");
    assert_eq!(fail["selection_reason"], "candidate_inadmissible");
    // No automatic relaxation if every available plan fails.
    for row in p["arms"][0]["outcomes"].as_array_mut().unwrap() {
        row["details"]["essential_periods"][0]["shortfall_usd"] = json!(1.);
        row["essential_shortfall_usd"] = json!(1.);
    }
    let both = compare(&p, &prefs);
    assert_eq!(both["selection_reason"], "no_admissible_plan");
    assert!(both["conditional_preferred"].is_null());
}

#[test]
fn missing_and_uncertain_essentials_are_not_admissible_and_tiny_events_survive_rounding() {
    let (mut p, mut prefs) = gated_fixture(200);
    prefs
        .admissibility
        .as_mut()
        .unwrap()
        .max_failure_probability = 1e-5;
    let result = compare(&p, &prefs);
    assert_eq!(
        result["essentials_admissibility"]["reference"]["status"],
        "insufficient_evidence"
    );
    assert_eq!(result["selection_reason"], "essentials_evidence_unresolved");
    for row in p["arms"][1]["outcomes"].as_array_mut().unwrap() {
        // Coverage rounds to one; the event indicator must still record it.
        row["details"]["essential_periods"][0]["shortfall_usd"] = json!(1e-20);
        row["essential_shortfall_usd"] = json!(1e-20);
    }
    let result = compare(&p, &prefs);
    assert_eq!(
        result["essentials_admissibility"]["candidate"]["failures"],
        200
    );
    assert_eq!(
        result["essentials_admissibility"]["candidate"]["status"],
        "inadmissible"
    );
    p["arms"][0]["outcomes"][0]["details"]["essential_periods"] = Value::Null;
    let result = compare(&p, &prefs);
    assert!(result["essentials_admissibility"]["reference"].is_null());
    assert_eq!(
        result["missing_capabilities"]["essential_periods_with_need"],
        1
    );
    assert!(result["conditional_preferred"].is_null());
}

#[test]
fn funding_evidence_rejects_unknown_units_overlaps_duplicates_and_changed_aspirations() {
    let (p, prefs) = gated_fixture(2);
    for (key, value) in [
        ("unit", json!("housing_outcome")),
        ("unit", json!("dollars")),
        ("overlapping_credit", json!(true)),
    ] {
        let mut bad = p.clone();
        bad["arms"][0]["outcomes"][0]["goal_funding_by_year"][0][key] = value;
        assert!(packet::compare(&bad, "baseline", "candidate", Some(&prefs), options()).is_err());
    }
    for value in [json!(-1.), json!(90.)] {
        let mut bad = p.clone();
        bad["arms"][0]["outcomes"][0]["goal_funding_by_year"][0]["years"][0]["planned"] = value;
        assert!(packet::compare(&bad, "baseline", "candidate", Some(&prefs), options()).is_err());
    }
    let mut bad = p.clone();
    let duplicate = bad["arms"][0]["outcomes"][0]["goal_funding_by_year"][0].clone();
    bad["arms"][0]["outcomes"][0]["goal_funding_by_year"]
        .as_array_mut()
        .unwrap()
        .push(duplicate);
    assert!(packet::compare(&bad, "baseline", "candidate", Some(&prefs), options()).is_err());
    let mut absent = p.clone();
    absent["arms"][0]["outcomes"][0]["goal_funding_by_year"] = Value::Null;
    assert_eq!(
        compare(&absent, &prefs)["missing_capabilities"]["goal_funding_by_year"],
        1
    );
    let mut unconverted = prefs.clone();
    unconverted.spending.pop();
    unconverted.goals[1].score_definition = "synthetic attainment".into();
    assert!(packet::compare(&p, "baseline", "candidate", Some(&unconverted), options()).is_err());
    let mut bad = prefs.clone();
    bad.essentials.weight = Some(1.);
    assert!(bad.validate().is_err());
    bad = prefs.clone();
    bad.schema_version = 2;
    assert!(bad.validate().is_err());
}

#[test]
fn spending_aggregation_caps_and_empty_lifecycle_are_explicit() {
    let (mut p, prefs) = gated_fixture(2);
    for arm in p["arms"].as_array_mut().unwrap() {
        for row in arm["outcomes"].as_array_mut().unwrap() {
            row["goal_funding_by_year"][0]["years"] = json!([
                {"year":2026,"funded":50.,"planned":100.},
                {"year":2027,"funded":0.,"planned":300.}]);
            row["goal_funding_by_year"][1]["years"] = json!([]);
        }
    }
    let out = compare(&p, &prefs);
    assert_eq!(
        out["path_utilities"][0]["reference"]["attainment"]["senior"],
        0.125
    );
    assert_eq!(
        out["path_utilities"][0]["reference"]["attainment"]["junior"],
        1.
    );
    for arm in p["arms"].as_array_mut().unwrap() {
        for row in arm["outcomes"].as_array_mut().unwrap() {
            row["goal_funding_by_year"][0]["years"][0]["funded"] = json!(500.);
        }
    }
    assert_eq!(
        compare(&p, &prefs)["path_utilities"][0]["reference"]["attainment"]["senior"],
        1.
    );
}

#[test]
fn half_gradient_is_opt_in_order_independent_and_uses_positions_not_rank_gaps() {
    let (_, mut prefs) = gated_fixture(2);
    prefs.goals[1].priority = 19;
    prefs.goals.reverse();
    prefs.apply_priority_gradient(0.5).unwrap();
    assert_eq!(prefs.goals[0].weight, Some(0.5));
    assert_eq!(prefs.goals[1].weight, Some(1.));
    prefs.goals[0].priority = 1;
    assert!(prefs.apply_priority_gradient(0.5).is_err());
    prefs.review_status = ReviewStatus::Reviewed;
    assert!(prefs.apply_priority_gradient(0.5).is_err());
}

#[test]
fn housing_product_and_spending_mapping_coexist_without_counting_grades() {
    let (mut p, mut prefs) = housing_fixture();
    prefs.schema_version = 3;
    prefs.essentials.weight = None;
    prefs.admissibility = gated_fixture(2).1.admissibility;
    prefs.spending = vec!["junior".into()];
    prefs.goals[1].score_definition = scoring::goal_utility::funding::MAPPING.into();
    prefs.apply_priority_gradient(0.5).unwrap();
    for arm in p["arms"].as_array_mut().unwrap() {
        for row in arm["outcomes"].as_array_mut().unwrap() {
            row["goal_funding_by_year"] = json!([
                {"goal":"junior","unit":"real_usd","overlapping_credit":false,"years":[{"year":2026,"funded":90.,"planned":100.}]},
                {"goal":"family_grade_r1","unit":"housing_outcome","overlapping_credit":true,"years":[]},
                {"goal":"family_grade_r2","unit":"housing_outcome","overlapping_credit":true,"years":[]}]);
        }
    }
    let out = compare(&p, &prefs);
    assert_eq!(
        out["path_utilities"][0]["reference"]["attainment"],
        json!({"family_housing_quality":0.875,"junior":0.9})
    );
}
