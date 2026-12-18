//! Synthetic paired worlds for the bound nominal production scorer.
use serde_json::{Value, json};
use std::{path::Path, process::Command};
fn invoke(p: &Path, flags: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_finplan"))
        .current_dir(p)
        .env("RAYON_NUM_THREADS", "2")
        .args(["score", "--plan", "plan.yaml", "--trial", "trial.json"])
        .args(flags)
        .output()
        .unwrap()
}
fn rows(output: std::process::Output) -> Vec<Value> {
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::Deserializer::from_slice(&output.stdout)
        .into_iter::<Value>()
        .map(Result::unwrap)
        .collect()
}
#[test]
fn bound_nominal_policy_drives_cash_tax_reports_and_paired_outcomes() {
    nominal_policy(false);
}
#[test]
fn accounted_reference_flows_through_the_native_scorer() {
    nominal_policy(true);
}
fn nominal_policy(accounted_reference: bool) {
    // Exercise the supported production continuation. Omitted lot selection is
    // the legacy proportional path, covered by the short reference fixture.
    let accounting = json!({"schema_version":1,
        "lot_selection":"us_highest_basis_within_security",
        "currency":{"initial_cad_to_usd":0.73,"expected_us_inflation_annual":0.02,"expected_ca_inflation_annual":0.025},
        "tax_tables":{"opening_year":2026,"opening_index":{"us":"1","ca":"1"}}});
    let dir = tempfile::tempdir().unwrap();
    let p = dir.path();
    std::fs::write(p.join("lots.csv"),"Symbol,Quantity,PositionValue,CostBasisMoney,OpenDateTime,HoldingPeriodDateTime,AssetClass\nVTI,500,500000,400000,20200102;120000,20200102;120000,STK\nVTI,500,500000,450000,20210102;120000,20210102;120000,STK\n").unwrap();
    std::fs::write(p.join("plan.yaml"),r#"
evaluation_date: 2026-10-05
tax: proportional
cash_buffer: {months: 3, currency: usd}
members: [{name: alice, birth_year: 1940, sex: female}]
accounts:
  - {name: broker, owner: alice, type: taxable, lots_file: lots.csv}
  - name: pension
    owner: alice
    type: ucrp
    balance: 1000
    retirement_facts:
      confirmed_on: 2026-10-05
      provenance: household_attestation
      employment_ended: true
      ucrp: {pension_vested: false, benefit: refund_of_accumulations, annual_nominal_interest: 0.06, withdrawal_policy: when_needed, withdrawal_tax: ordinary_income}
income: []
expenses:
  essential: [{name: rent, amount_per_yr: 12000, end_year: 2050}]
  flexible: [{name: travel, amount_per_yr: 1000, end_year: 2050}]
goals:
  - id: travel
    priority: 1
    binds: [{lines: [travel]}]
opening_tax_year:
  as_of: 2026-10-05
  provenance: synthetic fixture
  income: []
  tax_paid_usd: {value: 0, low: 0, high: 0, provenance: fixture}
  tax_paid_cad: {}
  remaining_income: {}
"#).unwrap();
    let plan = p.join("plan.yaml");
    let loaded = plan_loader::load_plan(&plan).unwrap();
    let n = sim::horizon::horizon_from_log(&loaded.log).len_months as usize;
    let market_forecast = sim::market_forecast::GlobalForecast::household();
    let moments = market_forecast.opening_moments().unwrap();
    let mut params = json!({"market_forecast":market_forecast,"schema_version":2,"accounting":accounting,"expected_wealth_usd":1000000.,
        "assumptions":{"gamma":0.79,"stock_monthly":moments.stock_monthly,"bond_monthly":moments.bond_monthly,"stock_annual_log_variance":moments.stock_annual_log_variance},
        "own_source":{"path":plan,"fingerprint":plan_loader::plan_fingerprint(&plan).unwrap()},
        "own":{"income":vec![0.;n],"essential":vec![1000.;n],"flexible":vec![1000./12.;n]},"shared":[]});
    if accounted_reference {
        params["accounted_reference"] = json!(true);
    }
    let trial =
        json!({"strategy":"conditional-plan","params":params,"seeds":[3217,3218],"tail_alpha":0.1});
    std::fs::write(p.join("trial.json"), serde_json::to_vec(&trial).unwrap()).unwrap();
    let request = json!({"schema_version":2,"account":"broker","as_of":"2026-10-05","source_revision":"a".repeat(64),"cash_usd":0,"cad_per_usd":1.5,
        "lots":[{"symbol":"VTI","quantity":500,"value_usd":500000,"basis_usd":400000,"basis_cad":400000.0/0.73,"acquired":"2020-01-02"},{"symbol":"VTI","quantity":500,"value_usd":500000,"basis_usd":450000,"basis_cad":450000.0/0.73,"acquired":"2021-01-02"}],
        "candidates":[{"id":"noop","sales":[],"buys":[],"fees_usd":0},
            {"id":"original","sales":[{"lot":0,"fraction":0.1}],"buys":[{"symbol":"VTI","quantity":49.999,"value_usd":49999}],"fees_usd":1},
            {"id":"alternative","sales":[{"lot":1,"fraction":0.1}],"buys":[{"symbol":"VTI","quantity":49.999,"value_usd":49999}],"fees_usd":1}]});
    std::fs::write(p.join("trades.json"), serde_json::to_vec(&request).unwrap()).unwrap();

    let flags = [
        "--market_deck",
        "global-developed-with-housing",
        "--opening_trades",
        "trades.json",
        "--offline_conditional_comparison",
        "--emit_per_path",
        "--per_path_csv",
        "scores.csv",
        "--opening_audit_dir",
        "audit",
    ];
    let mut validation = flags.to_vec();
    validation.push("--validate_only");
    let preflight = rows(invoke(p, &validation));
    assert_eq!(preflight.len(), 4);
    for row in &preflight {
        assert_eq!(row["worlds_generated"], 0);
        assert_eq!(
            row["provenance"]["binding"]["path_log"]["simulated_per_lot_sales"],
            "omitted"
        );
        assert_eq!(
            row["provenance"]["binding"]["household_accounting"],
            accounting
        );
        assert_eq!(
            row["provenance"]["binding"]["investment_accounting"]["annual_tax_aggregation"],
            "source_date_nominal"
        );
        assert_eq!(
            row["provenance"]["binding"]["investment_accounting"]["tax_reference_validated"],
            false
        );
    }
    let output = rows(invoke(p, &flags));
    assert_eq!(output.len(), 4);
    // Check's single-basket trajectory is the same native intervention as
    // Optimize's paired arm, including its pre-trade adopted reference.
    let selected_flags = [
        "--market_deck",
        "global-developed-with-housing",
        "--opening_trades",
        "trades.json",
        "--offline_conditional_comparison",
        "--opening_arm",
        "original",
        "--emit_path_outcomes",
        "--emit_per_path",
        "--per_path_csv",
        "selected.csv",
        "--emit_monthly_profile",
        "--monthly_profile_per_path_csv",
        "selected-monthly.csv",
    ];
    let mut selected_validation = selected_flags.to_vec();
    selected_validation.push("--validate_only");
    let admitted = rows(invoke(p, &selected_validation));
    assert_eq!(admitted.len(), 1);
    assert_eq!(admitted[0]["worlds_generated"], 0);
    assert_eq!(admitted[0]["opening_trade"]["id"], "original");
    assert!(!p.join("selected.csv").exists());
    assert!(!p.join("selected-monthly.csv").exists());
    let selected = rows(invoke(p, &selected_flags));
    assert_eq!(selected.len(), 1);
    assert_eq!(selected[0]["per_path"], output[2]["per_path"]);
    assert_eq!(selected[0]["path_outcomes"], output[2]["path_outcomes"]);
    assert!(selected[0]["monthly_profile"].is_array());
    assert!(p.join("selected.csv").exists());
    assert!(p.join("selected-monthly.csv").exists());
    let invalid = selected_validation
        .iter()
        .map(|flag| {
            if *flag == "original" {
                "missing"
            } else {
                *flag
            }
        })
        .collect::<Vec<_>>();
    assert!(!invoke(p, &invalid).status.success());
    let mut ambiguous = flags.to_vec();
    ambiguous.extend(["--emit_monthly_profile", "--validate_only"]);
    assert!(!invoke(p, &ambiguous).status.success());
    for row in &output {
        assert_eq!(row["household_accounting"], accounting);
        assert_eq!(row["annual_tax_policy"]["mode"], "native_preferred");
        let tax_years = &row["annual_tax_policy"]["path_years"];
        assert!(tax_years["paired_path_years"].is_u64());
        assert!(tax_years["compatibility_path_years"].is_object());
        let outcomes = &row["path_outcomes"];
        assert_eq!(outcomes["numeraire"], "real_usd");
        let paths = outcomes["paths"].as_array().unwrap();
        assert_eq!(paths.len(), 2);
        for path in paths {
            assert_eq!(path["world_id"], path["seed"]);
            let observation = &path["observation"];
            assert!(observation["terminal_wealth_usd"].is_number());
            assert!(observation["essential_shortfall_usd"].is_number());
            assert!(observation["flexible_planned_usd"].as_f64().unwrap() > 0.);
            assert!(observation["flexible_paid_usd"].is_number());
            assert_eq!(
                observation["details"].get("tax_periods"),
                Some(&Value::Null)
            );
        }
    }
    assert_eq!(output[0]["per_path"], output[1]["per_path"]);
    assert_eq!(output[0]["path_outcomes"], output[1]["path_outcomes"]);
    // Equal proceeds and fees, different exact-lot basis: the live tax engine
    // must preserve the resulting difference through household outcomes.
    assert_ne!(output[2]["path_outcomes"], output[3]["path_outcomes"]);
    let audit: Value =
        serde_json::from_slice(&std::fs::read(p.join("audit/tax.noop.json")).unwrap()).unwrap();
    assert_eq!(audit.as_array().unwrap().len(), 2);
    for path in audit.as_array().unwrap() {
        assert!(!path["years"].as_array().unwrap().is_empty());
        for year in path["years"].as_array().unwrap() {
            assert_eq!(year["accounting"], "source_date_nominal");
            if year["annual_engine"] == "common_unit_compatibility" {
                assert!(
                    year["compatibility_reason"]
                        .as_str()
                        .is_some_and(|r| !r.is_empty())
                );
            } else {
                assert_eq!(year["annual_engine"], "paired_usd_cad");
                assert!(year["native_bills"].is_object());
            }
            assert!(year["table_indices"]["us"].as_str().is_some());
            assert!(year["table_indices"]["ca"].as_str().is_some());
            assert!(year["assessment_valuation"].is_object());
            assert!(year["cash_paid_nominal_usd"].as_str().is_some());
        }
    }
    // Plan/Check can ask the same evaluator for complete household outcomes
    // without inventing an opening trade. The source book is identical here.
    let plan_preflight = rows(invoke(
        p,
        &[
            "--market_deck",
            "global-developed-with-housing",
            "--per_path_csv",
            "plan-preflight.csv",
            "--emit_path_outcomes",
            "--validate_only",
        ],
    ));
    assert_eq!(plan_preflight.len(), 1);
    assert_eq!(plan_preflight[0]["kind"], "conditional_policy_validation");
    assert_eq!(plan_preflight[0]["worlds_generated"], 0);
    assert_eq!(plan_preflight[0]["execution_authority"], false);
    assert_eq!(plan_preflight[0]["opening_trade"], Value::Null);
    assert_eq!(
        plan_preflight[0]["provenance"]["binding"]["household_accounting"],
        accounting
    );
    assert!(!p.join("plan-preflight.csv").exists());
    assert!(!invoke(p, &["--validate_only"]).status.success());
    let planning = rows(invoke(
        p,
        &[
            "--market_deck",
            "global-developed-with-housing",
            "--per_path_csv",
            "plan-scores.csv",
            "--emit_path_outcomes",
            "--emit_per_path",
        ],
    ));
    assert_eq!(planning.len(), 1);
    assert_eq!(planning[0]["household_accounting"], accounting);
    assert_eq!(
        planning[0]["path_outcomes"]["paths"],
        output[0]["path_outcomes"]["paths"]
    );
    let planning_receipt: Value =
        serde_json::from_slice(&std::fs::read(p.join("plan-scores.csv.provenance.json")).unwrap())
            .unwrap();
    assert_eq!(
        planning_receipt["binding"]["household_accounting"],
        accounting
    );
    assert_eq!(
        planning[0]["path_outcomes"]["worlds"],
        planning_receipt["compatibility"]["worlds"]
    );
    assert_eq!(planning[0]["path_outcomes"]["execution_authority"], false);
    // Check's spending profile is extracted in the same pass, without changing
    // household outcomes or rerunning another accounting implementation.
    let combined = rows(invoke(
        p,
        &[
            "--market_deck",
            "global-developed-with-housing",
            "--per_path_csv",
            "plan-profile-scores.csv",
            "--emit_path_outcomes",
            "--emit_monthly_profile",
            "--emit_per_path",
        ],
    ));
    assert_eq!(combined.len(), 1);
    assert_eq!(combined[0]["path_outcomes"], planning[0]["path_outcomes"]);
    assert!(combined[0]["monthly_profile"].is_array());
    assert_eq!(
        planning[0]["execution_tax_status"],
        combined[0]["execution_tax_status"]
    );
    assert_eq!(
        planning[0]["execution_tax_status"]
            .as_array()
            .unwrap()
            .len(),
        2
    );
    let missing_receipt = invoke(p, &["--emit_path_outcomes"]);
    assert!(!missing_receipt.status.success());
    // The ordinary scalar reporting branch must also use nominal replay.
    let scalar = invoke(p, &["--market_deck", "global-developed-with-housing"]);
    if accounted_reference {
        assert!(!scalar.status.success());
        assert!(
            String::from_utf8_lossy(&scalar.stderr)
                .contains("accounted reference requires retained, input-bound score provenance")
        );
    } else {
        let scalar = rows(scalar);
        assert_eq!(
            scalar[0]["tax_summary"]["valuation"],
            "assessment_date_today_usd"
        );
        assert_eq!(scalar[0]["household_accounting"], accounting);
    }
    // Check's allowance alternative changes only the declared spending rule;
    // it still runs and reconciles the full native nominal household book.
    let mut allowance_trial = trial.clone();
    allowance_trial["params"]["spending"] = json!("tpaw");
    std::fs::write(
        p.join("trial.json"),
        serde_json::to_vec(&allowance_trial).unwrap(),
    )
    .unwrap();
    let allowance_flags = [
        "--market_deck",
        "global-developed-with-housing",
        "--per_path_csv",
        "allowance-scores.csv",
        "--emit_path_outcomes",
        "--emit_monthly_profile",
        "--emit_per_path",
    ];
    let mut allowance_validation = allowance_flags.to_vec();
    allowance_validation.push("--validate_only");
    let allowance_preflight = rows(invoke(p, &allowance_validation));
    assert_eq!(
        allowance_preflight[0]["provenance"]["decision"]["params"]["spending"],
        "tpaw"
    );
    assert_eq!(
        allowance_preflight[0]["provenance"]["binding"],
        plan_preflight[0]["provenance"]["binding"]
    );
    let allowance = rows(invoke(p, &allowance_flags));
    for (planned_path, allowance_path) in planning[0]["path_outcomes"]["paths"]
        .as_array()
        .unwrap()
        .iter()
        .zip(allowance[0]["path_outcomes"]["paths"].as_array().unwrap())
    {
        let planned = &planned_path["observation"]["opening_budget"];
        let full = &allowance_path["observation"]["opening_budget"];
        assert_eq!(planned["current_targets_funded"], true);
        assert_eq!(full["current_targets_funded"], true);
        assert_eq!(
            planned["essential_target_usd"],
            full["essential_target_usd"]
        );
        assert_eq!(planned["flexible_target_usd"], full["flexible_target_usd"]);
        assert!(
            full["extra_after_scheduled_usd"].as_f64().unwrap()
                > planned["extra_after_scheduled_usd"].as_f64().unwrap()
        );
    }
    assert_eq!(allowance[0]["household_accounting"], accounting);
    assert_eq!(
        allowance[0]["path_outcomes"]["worlds"],
        planning[0]["path_outcomes"]["worlds"]
    );
    assert!(
        allowance[0]["monthly_profile"][0]["mean_realized_flex_plus_disc"]
            .as_f64()
            .unwrap()
            > combined[0]["monthly_profile"][0]["mean_realized_flex_plus_disc"]
                .as_f64()
                .unwrap()
    );
    std::fs::write(p.join("trial.json"), serde_json::to_vec(&trial).unwrap()).unwrap();
    // A forecast bound to this calendar rejects altered simulation assumptions
    // at zero-world admission, rather than silently evaluating a different model.
    for extra in [
        vec!["--global_safe_asset", "real-tips"],
        vec!["--global_equity", "us-tilt"],
        vec!["--equity_real_drift", "0.02"],
    ] {
        let mut mismatched = validation.clone();
        mismatched.extend(extra.iter().copied());
        let output = invoke(p, &mismatched);
        assert!(!output.status.success());
        let stderr = String::from_utf8_lossy(&output.stderr);
        let expected = if extra[0] == "--equity_real_drift" {
            "native market forecast differs from simulation"
        } else {
            "native forecast differs from the sampled market"
        };
        assert!(stderr.contains(expected), "{extra:?}: {stderr}");
    }
    let mut changed = trial.clone();
    changed["params"]["assumptions"]["stock_monthly"] = json!(moments.stock_monthly - 0.005 / 12.);
    std::fs::write(p.join("trial.json"), serde_json::to_vec(&changed).unwrap()).unwrap();
    let output = invoke(p, &validation);
    assert!(!output.status.success());
    assert!(
        String::from_utf8_lossy(&output.stderr)
            .contains("forecast differs from its declared market calendar")
    );
    std::fs::write(p.join("trial.json"), serde_json::to_vec(&trial).unwrap()).unwrap();
    // Missing calendar legs and a changed opening year fail before worlds.
    let rejected = invoke(p, &["--validate_only"]);
    assert!(!rejected.status.success());
    let mut invalid = trial.clone();
    invalid["params"]["accounting"]["tax_tables"]["opening_year"] = json!(2025);
    std::fs::write(p.join("trial.json"), serde_json::to_vec(&invalid).unwrap()).unwrap();
    assert!(!invoke(p, &validation).status.success());
}
