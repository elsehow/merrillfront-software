//! Native nominal opening comparisons and rejection of the superseded contract.
//! Synthetic futures only; never uses a frozen household study's futures.
use serde_json::{Value, json};
use std::{path::Path, process::Command};

fn invoke(root: &Path, extra: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_finplan"))
        .current_dir(root)
        .args([
            "score",
            "--plan",
            "plan.yaml",
            "--trial",
            "trial.json",
            "--opening_trades",
            "trades.json",
            "--emit_goal_scorecard",
            "--emit_per_path",
            "--goal_scores_per_path_csv",
            "scores.csv",
            "--market_deck",
            "global-developed-with-housing",
        ])
        .args(extra)
        .output()
        .unwrap()
}
fn rows(output: std::process::Output) -> Vec<Value> {
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .map(|s| serde_json::from_str(s).unwrap())
        .collect()
}

#[test]
fn source_bound_native_openings_export_reconciling_paired_resources() {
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
    jnd: 0.05
    unit: {kind: fraction_of_cost_funded}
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
    let params = json!({"schema_version":2,"market_forecast":market_forecast,"expected_wealth_usd":1000000.,
        "accounting":{"schema_version":1,"lot_selection":"us_highest_basis_within_security",
            "currency":{"initial_cad_to_usd":0.73,"expected_us_inflation_annual":0.02,"expected_ca_inflation_annual":0.025},
            "tax_tables":{"opening_year":2026,"opening_index":{"us":"1","ca":"1"}}},
        "assumptions":{"gamma":0.79,"stock_monthly":moments.stock_monthly,"bond_monthly":moments.bond_monthly,"stock_annual_log_variance":moments.stock_annual_log_variance},
        "own_source":{"path":plan,"fingerprint":plan_loader::plan_fingerprint(&plan).unwrap()},
        "own":{"income":vec![0.;n],"essential":vec![1000.;n],"flexible":vec![1000./12.;n]},"shared":[]});
    let mut trial =
        json!({"strategy":"conditional-plan","params":params,"seeds":[991,992],"tail_alpha":0.1});
    std::fs::write(p.join("trial.json"), serde_json::to_vec(&trial).unwrap()).unwrap();
    let request = json!({"schema_version":2,"account":"broker","as_of":"2026-10-05","source_revision":"a".repeat(64),"cash_usd":0,"cad_per_usd":1.5,
        "lots":[{"symbol":"VTI","quantity":500,"value_usd":500000,"basis_usd":400000,"basis_cad":400000.0/0.73,"acquired":"2020-01-02"},{"symbol":"VTI","quantity":500,"value_usd":500000,"basis_usd":450000,"basis_cad":450000.0/0.73,"acquired":"2021-01-02"}],
        "candidates":[{"id":"noop","sales":[],"buys":[],"fees_usd":0},{"id":"cash_probe","sales":[],"buys":[],"fees_usd":0,"cash_topup_usd":100},
            {"id":"original","sales":[{"lot":0,"fraction":0.1}],"buys":[{"symbol":"VTI","quantity":49.999,"value_usd":49999}],"fees_usd":1},
            {"id":"alternative","sales":[{"lot":1,"fraction":0.1}],"buys":[{"symbol":"VTI","quantity":49.999,"value_usd":49999}],"fees_usd":1}]});
    std::fs::write(p.join("trades.json"), serde_json::to_vec(&request).unwrap()).unwrap();
    let mut legacy = trial.clone();
    legacy["params"]["schema_version"] = json!(1);
    legacy["params"]
        .as_object_mut()
        .unwrap()
        .remove("accounting");
    std::fs::write(p.join("trial.json"), serde_json::to_vec(&legacy).unwrap()).unwrap();
    for flags in [
        vec!["--offline_conditional_comparison"],
        vec!["--offline_conditional_comparison", "--validate_only"],
    ] {
        let rejected = invoke(p, &flags);
        assert!(!rejected.status.success());
        assert!(
            String::from_utf8_lossy(&rejected.stderr)
                .contains("schema_version 2 source-bound nominal accounting")
        );
        assert!(!p.join("scores.hold.csv").exists());
    }
    std::fs::write(p.join("trial.json"), serde_json::to_vec(&trial).unwrap()).unwrap();
    assert!(!invoke(p, &[]).status.success());
    let validation = rows(invoke(
        p,
        &["--offline_conditional_comparison", "--validate_only"],
    ));
    assert_eq!(validation.len(), 5);
    assert!(!p.join("scores.hold.csv").exists());
    assert!(
        validation
            .iter()
            .all(|r| r["worlds_generated"] == 0 && r["execution_authority"] == false)
    );
    assert!(validation.iter().all(|r| {
        r["provenance"]["binding"]["cash_buffer_target"]
            .as_f64()
            .is_some_and(|target| target > 0.)
    }));
    let account_rules = &validation[0]["provenance"]["binding"]["account_continuation"];
    assert!(!account_rules.as_array().unwrap().is_empty());
    assert!(
        validation
            .iter()
            .all(|r| &r["provenance"]["binding"]["account_continuation"] == account_rules)
    );
    assert!(
        account_rules
            .as_array()
            .unwrap()
            .iter()
            .all(|a| a.get("id").is_none())
    );
    let output = rows(invoke(p, &["--offline_conditional_comparison"]));
    assert_eq!(output.len(), 5);
    assert_eq!(
        output[0]["household_resources"],
        output[1]["household_resources"]
    );
    assert_ne!(
        output[0]["household_resources"],
        output[2]["household_resources"]
    );
    assert_ne!(
        output[3]["household_resources"],
        output[4]["household_resources"]
    );
    for row in &output {
        let resources = &row["household_resources"];
        assert_eq!(resources["time_preference"], 0.);
        assert_eq!(resources["execution_authority"], false);
        assert_eq!(
            resources["scope"],
            "conditional_native_discounted_consumption_services_plus_post_tax_estate"
        );
        for path in resources["paths"].as_array().unwrap() {
            assert_eq!(path["world_id"], path["seed"]);
            let o = &path["observation"];
            let spending = o["spending_pv_usd"].as_f64().unwrap();
            let estate = o["estate_pv_usd"].as_f64().unwrap();
            assert!((spending + estate - o["resources_usd"].as_f64().unwrap()).abs() < 1e-8);
            let monthly: f64 = o["details"]["spending_periods"]
                .as_array()
                .unwrap()
                .iter()
                .map(|m| m["realized_usd"].as_f64().unwrap())
                .sum();
            assert!((spending - monthly).abs() < 1e-8);
            assert!(o["details"]["goal_periods"].is_null());
            assert_eq!(o["goal_scores"].as_array().unwrap().len(), 1);
            assert_eq!(o["goal_funded_usd"].as_array().unwrap().len(), 1);
        }
    }
    // Exercise the actual Python comparison boundary with these synthetic
    // native receipts, including source/CSV hashes and monthly reconciliation.
    std::fs::write(
        p.join("validation.json"),
        serde_json::to_vec(&validation).unwrap(),
    )
    .unwrap();
    std::fs::write(
        p.join("score.jsonl"),
        output.iter().map(|r| format!("{r}\n")).collect::<String>(),
    )
    .unwrap();
    let adapter = Command::new("python3").current_dir(p)
        .env("PYTHONPATH",Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().parent().unwrap())
        .args(["-c",r#"
import json
from pathlib import Path
from tools.comparison.native import template, export
from tools.comparison.contract import pair
receipt=json.loads(Path('scores.original.csv.provenance.json').read_text())
design=dict(reference='original',candidate='alternative',world_ids=[991,992],request=json.loads(Path('trades.json').read_text()),
    goals=[dict(id=k,label=k,score_definition=v) for k,v in receipt['compatibility']['goals'].items()])
t=template(json.loads(Path('validation.json').read_text()),design)
packet=export(Path('.'),design,t)
a,b,goals=pair(packet,'original','alternative')
assert len(a)==2 and len(b)==2 and goals==['travel']
assert a!=b
changed=json.loads(json.dumps(t));changed['arms'][0]['provenance']['engine']='0'*64
try: export(Path('.'),design,changed)
except ValueError: pass
else: raise AssertionError('changed engine accepted')
design['world_ids']=[993,994]
try: template(json.loads(Path('validation.json').read_text()),design)
except ValueError: pass
else: raise AssertionError('substituted futures accepted')
"#]).output().unwrap();
    assert!(
        adapter.status.success(),
        "{}",
        String::from_utf8_lossy(&adapter.stderr)
    );
    trial["params"]["own_source"]["fingerprint"] = json!("0".repeat(64));
    std::fs::write(p.join("trial.json"), serde_json::to_vec(&trial).unwrap()).unwrap();
    assert!(
        !invoke(p, &["--offline_conditional_comparison", "--validate_only"])
            .status
            .success()
    );
}
