//! CLI → shared conditional decisions → native tax/lot accounting. Synthetic only.
use serde_json::{Value, json};
use std::{path::Path, process::Command};

fn fixture(dir: &Path, account_type: &str) {
    std::fs::write(
        dir.join("plan.yaml"),
        format!(
            r#"
evaluation_date: 2026-01-01
tax: tax-aware
members: [{{name: alice, birth_year: 1930, sex: female}}]
accounts: [{{name: broker, owner: alice, type: {account_type}, balance: 1000000}}]
income: []
expenses:
  essential: [{{name: rent, amount_per_yr: 12000, end_year: 2045}}]
  flexible: []
"#
        ),
    )
    .unwrap();
    let plan = plan_loader::load_plan(dir.join("plan.yaml")).unwrap();
    let months = sim::horizon::horizon_from_log(&plan.log).len_months as usize;
    let forecast =
        json!({"income":vec![0.;months],"essential":vec![1000.;months],"flexible":vec![0.;months]});
    let trial = json!({"strategy":"conditional-plan","params":{
        "schema_version":1, "expected_wealth_usd":1000000,
        "assumptions":{"gamma":0.79,"stock_monthly":0.004,"bond_monthly":0.001,"stock_annual_log_variance":0.03},
        "own":forecast, "shared":[{"until_month":3,"held_stock":0.6,"forecast":forecast}],
    },"seeds":[42],"tail_alpha":0.1});
    std::fs::write(dir.join("trial.json"), serde_json::to_vec(&trial).unwrap()).unwrap();
}
fn run(dir: &Path, extra: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_finplan"))
        .current_dir(dir)
        .args([
            "score",
            "--plan",
            "plan.yaml",
            "--trial",
            "trial.json",
            "--emit_per_path",
        ])
        .args(extra)
        .env("RAYON_NUM_THREADS", "2")
        .output()
        .unwrap()
}
#[test]
fn shared_controller_runs_in_full_native_tax_scorer() {
    let dir = tempfile::tempdir().unwrap();
    fixture(dir.path(), "taxable");
    let out = run(dir.path(), &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let result: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert!(result.get("policy_score").is_some());
    assert!(result.get("tax_summary").is_some());
    assert!(result.get("per_path").is_some());
}

#[test]
fn opening_trades_are_refused_for_a_conditional_plan_before_reading_them() {
    let dir = tempfile::tempdir().unwrap();
    fixture(dir.path(), "taxable");
    let out = run(
        dir.path(),
        &[
            "--opening_trades",
            "absent.json",
            "--per_path_csv",
            "scores.csv",
        ],
    );
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("--opening_trades cannot be combined with a conditional-plan trial"),
        "{stderr}"
    );
    assert!(!dir.path().join("scores.csv").exists());
}
#[test]
fn prepared_rent_life_accepts_optional_ownership_goals_but_buys_require_contracts() {
    let dir = tempfile::tempdir().unwrap();
    let p = dir.path();
    fixture(p, "taxable");
    let mut plan = std::fs::read_to_string(p.join("plan.yaml")).unwrap();
    plan.push_str(
        r#"
housing_needs:
  - phase: family
    spec: {neighbourhood: burnaby, type: condo, beds: 2, niceness_percentile: 50}
    start_year: 2026
    end_year: 2035
    own_priority: 2
    flex_tiers:
      - priority: 1
        rent_spec: {neighbourhood: burnaby, type: condo, beds: 2, niceness_percentile: 80}
        buy_spec: {neighbourhood: burnaby, type: condo, beds: 2, niceness_percentile: 80}
  - phase: empty_nest
    spec: {neighbourhood: burnaby, type: condo, beds: 2, niceness_percentile: 50}
    start_year: 2036
    end_year: 2045
    rent_only: true
"#,
    );
    std::fs::write(p.join("plan.yaml"), plan).unwrap();
    let loaded = plan_loader::load_plan(p.join("plan.yaml")).unwrap();
    assert!(strategy::plan_has_housing_buy(&loaded.log));
    let cli = |args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_finplan"))
            .current_dir(p)
            .env("RAYON_NUM_THREADS", "2")
            .args(args)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        serde_json::from_slice::<Value>(&out.stdout).unwrap()
    };
    for tenure in ["rent", "house"] {
        let request = json!({"lives":[{"id":"synthetic","title":"Synthetic",
            "plan":p.join("plan.yaml"),"child_count":0,"salary_end_year":2026,
            "home":tenure,"housing_description":"Synthetic housing",
            "housing_outcomes":"nice_then_office"}]});
        std::fs::write(
            p.join("prepare.json"),
            serde_json::to_vec(&request).unwrap(),
        )
        .unwrap();
        let bundle = cli(&["tpaw-preview", "prepare", "--request", "prepare.json"]);
        std::fs::write(p.join("bundle.json"), serde_json::to_vec(&bundle).unwrap()).unwrap();
        std::fs::write(
            p.join("export.json"),
            serde_json::to_vec(&json!({
                "selected":["synthetic"], "relative_risk_aversion":0.79
            }))
            .unwrap(),
        )
        .unwrap();
        let export = cli(&[
            "tpaw-preview",
            "planning-inputs",
            "--bundle",
            "bundle.json",
            "--request",
            "export.json",
        ]);
        let mut trial = json!({"strategy":"conditional-plan",
            "params":export["policies"][0]["params"],"seeds":[83021],"tail_alpha":0.1});
        let contracts = trial["params"]["housing"]["contracts"].as_object().unwrap();
        assert_eq!(contracts.is_empty(), tenure == "rent");
        let save = |trial: &Value| {
            std::fs::write(p.join("trial.json"), serde_json::to_vec(trial).unwrap()).unwrap()
        };
        save(&trial);
        let flags = [
            "--market_deck",
            "global-developed-with-housing",
            "--per_path_csv",
            "scores.csv",
            "--emit_path_outcomes",
            "--validate_only",
        ];
        let out = run(p, &flags);
        assert!(
            out.status.success(),
            "{tenure}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let admitted: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(admitted["worlds_generated"], 0);
        if tenure == "house" {
            trial["params"]["housing"]["contracts"] = json!({});
            save(&trial);
            let rejected = run(p, &flags);
            assert!(!rejected.status.success());
            assert!(
                String::from_utf8_lossy(&rejected.stderr)
                    .contains("missing native housing contract")
            );
        }
        trial["params"].as_object_mut().unwrap().remove("housing");
        save(&trial);
        let rejected = run(p, &flags);
        assert!(!rejected.status.success());
        assert!(
            String::from_utf8_lossy(&rejected.stderr).contains("prepared native housing policy")
        );
    }
}
#[test]
fn unsupported_account_access_and_policy_overrides_fail_before_running() {
    let dir = tempfile::tempdir().unwrap();
    fixture(dir.path(), "roth_ira");
    let out = run(dir.path(), &[]);
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("unrestricted funding account"));
    fixture(dir.path(), "taxable");
    let out = run(dir.path(), &["--expected_tax_anchor"]);
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("runner overrides are incompatible"));
}

#[test]
fn observed_policy_supports_tax_off_but_refuses_distinct_source_forecasts() {
    let dir = tempfile::tempdir().unwrap();
    fixture(dir.path(), "taxable");
    let out = run(
        dir.path(),
        &["--sequencer", "off", "--initial_wealth", "1000000"],
    );
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let mut trial: Value =
        serde_json::from_slice(&std::fs::read(dir.path().join("trial.json")).unwrap()).unwrap();
    let income = trial["params"]["shared"][0]["forecast"]["income"]
        .as_array_mut()
        .unwrap();
    *income.last_mut().unwrap() = json!(9999.);
    std::fs::write(
        dir.path().join("trial.json"),
        serde_json::to_vec(&trial).unwrap(),
    )
    .unwrap();
    let out = run(dir.path(), &[]);
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("one common cashflow source"));
}

#[test]
fn mixed_reserved_book_requires_explicit_roth_dividend_deferral() {
    let dir = tempfile::tempdir().unwrap();
    fixture(dir.path(), "taxable");
    let path = dir.path().join("plan.yaml");
    let yaml = std::fs::read_to_string(&path).unwrap().replace(
        "balance: 1000000}]",
        "balance: 1000000}, {name: retirement, owner: alice, type: roth_ira, balance: 500000}]",
    );
    std::fs::write(&path, &yaml).unwrap();
    let out = run(dir.path(), &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let out = run(dir.path(), &["--market_deck", "global-developed"]);
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("confirmed Canadian election"));
}

#[test]
fn recognized_pension_dividends_run_in_conditional_accounting() {
    let dir = tempfile::tempdir().unwrap();
    fixture(dir.path(), "taxable");
    let path = dir.path().join("plan.yaml");
    let yaml = std::fs::read_to_string(&path).unwrap().replace(
        "balance: 1000000}]",
        "balance: 1000000}, {name: retirement, owner: alice, type: roth_ira, balance: 500000, retirement_facts: {confirmed_on: 2026-01-01, provenance: household_attestation, canadian_roth_election_filed: true}}]",
    );
    std::fs::write(path, yaml).unwrap();
    let out = run(dir.path(), &["--market_deck", "global-developed"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn source_branches_cannot_override_shared_retirement_access() {
    let dir = tempfile::tempdir().unwrap();
    fixture(dir.path(), "taxable");
    let plan = dir.path().join("plan.yaml");
    let actual = std::fs::read_to_string(&plan).unwrap().replace(
        "balance: 1000000}]",
        "balance: 1000000}, {name: retirement, owner: alice, type: 457b, balance: 500000, retirement_facts: {confirmed_on: 2026-01-01, provenance: household_attestation, employment_ended: true}}]",
    );
    std::fs::write(&plan, &actual).unwrap();
    let source = dir.path().join("source.yaml");
    std::fs::write(
        &source,
        actual.replace(
            "employment_ended: true",
            "employment_ended: true, account_type_confirmed: false",
        ),
    )
    .unwrap();
    let trial_path = dir.path().join("trial.json");
    let mut trial: Value = serde_json::from_slice(&std::fs::read(&trial_path).unwrap()).unwrap();
    trial["params"]["shared"][0]["source"] = json!({
        "path":source,
        "fingerprint":plan_loader::fingerprint::plan_fingerprint(&source).unwrap(),
    });
    std::fs::write(&trial_path, serde_json::to_vec(&trial).unwrap()).unwrap();
    let out = run(dir.path(), &[]);
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("share account continuation rules"));
}

#[test]
fn staged_conditional_sources_are_input_bound_and_check_shared_history() {
    let dir = tempfile::tempdir().unwrap();
    fixture(dir.path(), "taxable");
    let source_path = dir.path().join("source.yaml");
    let source_yaml = std::fs::read_to_string(dir.path().join("plan.yaml")).unwrap()
        .replace("income: []", "income: [{name: future_pay, member: alice, amount_per_yr: 120000, start_year: 2027, end_year: 2028}]");
    std::fs::write(&source_path, &source_yaml).unwrap();
    let fingerprint = plan_loader::fingerprint::plan_fingerprint(&source_path).unwrap();
    let trial_path = dir.path().join("trial.json");
    let mut trial: Value = serde_json::from_slice(&std::fs::read(&trial_path).unwrap()).unwrap();
    trial["params"]["shared"][0]["source"] = json!({"path":source_path,"fingerprint":fingerprint});
    // Force prepared forecasts to differ as well: the source adapter supplies
    // observed native income instead of using the resolved life's future.
    trial["params"]["shared"][0]["forecast"]["income"][12] = json!(10000.);
    std::fs::write(&trial_path, serde_json::to_vec(&trial).unwrap()).unwrap();
    let out = run(dir.path(), &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    std::fs::write(&source_path, source_yaml.replace("120000", "130000")).unwrap();
    let out = run(dir.path(), &[]);
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("fingerprint changed"));
    std::fs::write(
        &source_path,
        source_yaml.replace("start_year: 2027", "start_year: 2026"),
    )
    .unwrap();
    trial["params"]["shared"][0]["source"]["fingerprint"] =
        json!(plan_loader::fingerprint::plan_fingerprint(&source_path).unwrap());
    std::fs::write(&trial_path, serde_json::to_vec(&trial).unwrap()).unwrap();
    let out = run(dir.path(), &[]);
    assert!(!out.status.success());
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("shared cashflow history"),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}
