//! Synthetic integration of adopted native references; no reserved study futures.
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
fn reference_is_bound_before_worlds_and_survives_opening_interventions() {
    // Exercise the current exported continuation policy for the full horizon.
    // Proportional legacy disposal is covered by the short reference case;
    // repeated proportional sales otherwise dominate this fixture with lot churn.
    reference_case(1940, true);
}

#[test]
fn short_reference_archives_opening_and_refreshes_without_reanchoring() {
    reference_case(1916, false);
}

#[test]
fn short_reference_binds_explicit_lot_selection() {
    reference_case(1916, true);
}

fn reference_case(birth_year: u32, select_lots: bool) {
    let mut accounting = json!({"schema_version":1,
        "currency":{"initial_cad_to_usd":0.73,"expected_us_inflation_annual":0.02,"expected_ca_inflation_annual":0.025},
        "tax_tables":{"opening_year":2026,"opening_index":{"us":"1","ca":"1"}}});
    if select_lots {
        accounting["lot_selection"] = json!("us_highest_basis_within_security");
    }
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
"#.replace("birth_year: 1940", &format!("birth_year: {birth_year}"))).unwrap();
    let plan = p.join("plan.yaml");
    let loaded = plan_loader::load_plan(&plan).unwrap();
    let n = sim::horizon::horizon_from_log(&loaded.log).len_months as usize;
    let market_forecast = sim::market_forecast::GlobalForecast::household();
    let moments = market_forecast.opening_moments().unwrap();
    let params = json!({"market_forecast":market_forecast,"schema_version":2,"accounted_reference":true,"spending":"tpaw","accounting":accounting,"expected_wealth_usd":1000000.,
        "assumptions":{"gamma":0.79,"stock_monthly":moments.stock_monthly,"bond_monthly":moments.bond_monthly,"stock_annual_log_variance":moments.stock_annual_log_variance},
        "own_source":{"path":plan,"fingerprint":plan_loader::plan_fingerprint(&plan).unwrap()},
        "own":{"income":vec![0.;n],"essential":vec![1000.;n],"flexible":vec![1000./12.;n]},"shared":[]});
    let mut trial =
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
        "--emit_goal_scorecard",
        "--emit_per_path",
        "--goal_scores_per_path_csv",
        "scores.csv",
        "--opening_audit_dir",
        "audit",
    ];

    let mut validation = flags.to_vec();
    validation.push("--validate_only");
    let preflight = rows(invoke(p, &validation));
    assert_eq!(preflight.len(), 4);
    assert!(!p.join("scores.hold.csv").exists());
    assert!(!p.join("audit/accounted-references").exists());
    let declaration = &preflight[0]["accounted_reference"];
    for row in &preflight {
        assert_eq!(row["worlds_generated"], 0);
        assert_eq!(
            row["provenance"]["binding"]["path_log"]["simulated_per_lot_sales"],
            "omitted"
        );
        assert_eq!(row["accounted_reference"], *declaration);
        assert_eq!(
            row["provenance"]["decision"]["accounted_reference"],
            *declaration
        );
        assert_eq!(declaration["reference_worlds_generated"], 0);
        assert_eq!(declaration["scoring_futures_used"], false);
    }
    // The liquidation convention is part of the adopted continuation policy,
    // not an unbound runner optimization. Changing only it binds a different
    // reference, without generating either reference or scoring worlds.
    if select_lots {
        trial["params"]["accounting"]
            .as_object_mut()
            .unwrap()
            .remove("lot_selection");
        std::fs::write(p.join("trial.json"), serde_json::to_vec(&trial).unwrap()).unwrap();
        let proportional = rows(invoke(p, &validation));
        assert_eq!(proportional[0]["worlds_generated"], 0);
        assert_ne!(
            proportional[0]["accounted_reference"]["input_sha256"],
            declaration["input_sha256"]
        );
        trial["params"]["accounting"]["lot_selection"] = json!("us_highest_basis_within_security");
        std::fs::write(p.join("trial.json"), serde_json::to_vec(&trial).unwrap()).unwrap();
    }
    let output = rows(invoke(p, &flags));
    assert_eq!(output.len(), 4, "silent admission emits no extra rows");
    let reference = &output[0]["accounted_reference"];
    assert_eq!(reference["input_sha256"], declaration["input_sha256"]);
    assert_eq!(reference["reference_worlds_generated"], 1);
    assert_eq!(reference["months"], n);
    assert_eq!(reference["scoring_futures_used"], false);
    let snapshot = &reference["opening_snapshot"];
    let opening: Vec<events::EventEnvelope> =
        serde_json::from_str(snapshot["events_json"].as_str().unwrap()).unwrap();
    assert!(!opening.is_empty());
    assert_eq!(snapshot["event_count"], opening.len());
    assert!(
        opening
            .iter()
            .all(|event| !event.variant.starts_with("OpeningExecution::"))
    );
    let retained_path = p.join("audit/accounted-references").join(format!(
        "{}.json",
        reference["input_sha256"].as_str().unwrap()
    ));
    let retained: Value = serde_json::from_slice(&std::fs::read(&retained_path).unwrap()).unwrap();
    assert_eq!(retained["kind"], "conditional_accounted_reference");
    assert_eq!(retained["receipt"], *reference);
    let raw = retained["observations_json"].as_str().unwrap();
    let restored: strategy::conditional_plan::reference::AccountedReference =
        serde_json::from_str(raw).unwrap();
    assert_eq!(
        restored.binding(),
        reference["input_sha256"].as_str().unwrap()
    );
    assert_eq!(serde_json::to_string(&restored).unwrap(), raw);
    assert_eq!(
        std::fs::read_dir(p.join("audit/accounted-references"))
            .unwrap()
            .count(),
        1
    );
    for row in &output {
        assert_eq!(
            row["accounted_reference"], *reference,
            "proposed taxes and fees must not reset the adopted reference"
        );
    }
    assert_eq!(
        output[0]["household_resources"],
        output[1]["household_resources"]
    );
    assert_ne!(
        output[2]["household_resources"], output[3]["household_resources"],
        "different lot basis must still reach actual household outcomes"
    );
    std::fs::write(
        p.join("validation.json"),
        serde_json::to_vec(&preflight).unwrap(),
    )
    .unwrap();
    std::fs::write(
        p.join("score.jsonl"),
        output.iter().map(|r| format!("{r}\n")).collect::<String>(),
    )
    .unwrap();
    let adapter = Command::new("python3").current_dir(p)
        .env("PYTHONPATH", Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().parent().unwrap())
        .args(["-c", r#"
import json
from copy import deepcopy
from pathlib import Path
from tools.comparison.native import template, export, check_reference_completion
from tools.comparison.native_audit import audit
from tools.runs.native_reference import retained
receipt = json.loads(Path('scores.original.csv.provenance.json').read_text())
saved_reference = retained(Path('.'), receipt['accounted_reference'], required=True)
assert saved_reference['observation_sha256'] == receipt['accounted_reference']['observation_sha256']
design = dict(reference='original', candidate='alternative', world_ids=[3217,3218],
    request=json.loads(Path('trades.json').read_text()),
    goals=[dict(id=k,label=k,score_definition=v) for k,v in receipt['compatibility']['goals'].items()])
validation = json.loads(Path('validation.json').read_text())
packet = template(validation, design)
assert export('.', design, packet)['kind'] == 'paired_plan_outcomes'
assert audit('.', design, validation)['status'] == 'pass'
row = next(json.loads(s) for s in Path('score.jsonl').read_text().splitlines()
           if json.loads(s)['opening_trade']['id'] == 'original')
for change in ('input_sha256', 'months', 'scoring_futures_used', 'observation_sha256'):
    bad = deepcopy(receipt)
    bad['accounted_reference'][change] = None
    changed_row = dict(row, accounted_reference=bad['accounted_reference'])
    try: check_reference_completion(changed_row, bad)
    except ValueError: pass
    else: raise AssertionError('invalid completed reference accepted: ' + change)
bad = deepcopy(packet)
bad['arms'][0]['provenance']['accounting'] = '0'*64
try: export('.', design, bad)
except ValueError: pass
else: raise AssertionError('substituted reference identity accepted')
"#]).output().unwrap();
    assert!(
        adapter.status.success(),
        "{}",
        String::from_utf8_lossy(&adapter.stderr)
    );

    // An observed loss changes the actual book, not the adopted forecast.
    // Only marks and their source revision change; no tax/basis/date or plan
    // correction is hidden inside this explicitly bound refresh.
    let retained_hash = format!(
        "{:x}",
        <sha2::Sha256 as sha2::Digest>::digest(std::fs::read(&retained_path).unwrap())
    );
    let mut marked = request.clone();
    marked["source_revision"] = json!("b".repeat(64));
    for lot in marked["lots"].as_array_mut().unwrap() {
        lot["value_usd"] = json!(450000);
    }
    marked["candidates"] = json!([request["candidates"][0]]);
    std::fs::write(p.join("trades.json"), serde_json::to_vec(&marked).unwrap()).unwrap();
    let retained_arg = retained_path.to_str().unwrap();
    let mut refresh_flags = flags.to_vec();
    refresh_flags.extend([
        "--reference_refresh",
        retained_arg,
        "--reference_refresh_sha256",
        &retained_hash,
    ]);
    let mut refresh_validation = refresh_flags.clone();
    refresh_validation.push("--validate_only");
    let mut wrong_source = refresh_validation.clone();
    let bad_hash = "0".repeat(64);
    let hash_index = wrong_source
        .iter()
        .position(|f| *f == "--reference_refresh_sha256")
        .unwrap()
        + 1;
    wrong_source[hash_index] = &bad_hash;
    let rejected = invoke(p, &wrong_source);
    assert!(!rejected.status.success());
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("artifact hash differs"));
    let admitted = rows(invoke(p, &refresh_validation));
    assert_eq!(admitted[0]["accounted_reference"], *declaration);
    let refresh = &admitted[0]["provenance"]["decision"]["reference_refresh"];
    assert_eq!(refresh["reference_worlds_constructed_this_evaluation"], 0);
    assert_ne!(
        refresh["current_inputs"]["adopted_household"]["inputs_sha256"],
        reference["inputs"]["adopted_household"]["inputs_sha256"]
    );
    let refreshed = rows(invoke(p, &refresh_flags));
    for row in &refreshed {
        assert_eq!(row["accounted_reference"], *reference);
        assert_eq!(row["reference_refresh"], *refresh);
    }
    assert_ne!(
        refreshed[0]["household_resources"]["paths"],
        output[0]["household_resources"]["paths"]
    );
    let check_refresh = Command::new("python3").current_dir(p)
        .env("PYTHONPATH", Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().parent().unwrap())
        .args(["-c", r#"
import json
from pathlib import Path
from tools.comparison.native import reference_completion
receipt=json.loads(Path('scores.hold.csv.provenance.json').read_text())
assert reference_completion(receipt)['observation_sha256']==receipt['decision']['reference_refresh']['observation_sha256']
receipt['decision']['reference_refresh']['current_inputs']['policy']['assumptions']['gamma']=0.5
try: reference_completion(receipt)
except ValueError: pass
else: raise AssertionError('changed refresh policy accepted')
"#]).output().unwrap();
    assert!(
        check_refresh.status.success(),
        "{}",
        String::from_utf8_lossy(&check_refresh.stderr)
    );
    // Ordinary construction from the marked book is a different baseline.
    let recaptured = rows(invoke(p, &flags));
    assert_ne!(
        recaptured[0]["accounted_reference"]["observation_sha256"],
        reference["observation_sha256"]
    );
    std::fs::write(p.join("trades.json"), serde_json::to_vec(&request).unwrap()).unwrap();

    let unchanged_refresh = rows(invoke(p, &refresh_flags));
    for (old, refreshed) in output.iter().zip(&unchanged_refresh) {
        assert_eq!(
            old["household_resources"], refreshed["household_resources"],
            "restoring the same-date reference without new marks must preserve outcomes"
        );
    }

    // Different scoring worlds cannot construct a different planning reference.
    trial["seeds"] = json!([3221, 3222]);
    std::fs::write(p.join("trial.json"), serde_json::to_vec(&trial).unwrap()).unwrap();
    let other_preflight = rows(invoke(p, &validation));
    assert_eq!(other_preflight[0]["accounted_reference"], *declaration);
    let other = rows(invoke(p, &flags));
    assert_eq!(other[0]["accounted_reference"], *reference);
    assert_ne!(
        other[0]["household_resources"]["paths"][0]["world_id"],
        output[0]["household_resources"]["paths"][0]["world_id"]
    );

    // A changed accounting forecast must bind a different reference before
    // any scored world is generated. A drift override remains unsupported.
    trial["params"]["accounting"]["currency"]["expected_us_inflation_annual"] = json!(0.03);
    std::fs::write(p.join("trial.json"), serde_json::to_vec(&trial).unwrap()).unwrap();
    let changed = rows(invoke(p, &validation));
    assert_ne!(
        changed[0]["accounted_reference"]["input_sha256"],
        declaration["input_sha256"]
    );
    let mut bad_flags = validation.clone();
    bad_flags.extend(["--house_real_drift", "0.01"]);
    assert!(!invoke(p, &bad_flags).status.success());
    trial["params"]["accounted_reference"] = json!("true");
    std::fs::write(p.join("trial.json"), serde_json::to_vec(&trial).unwrap()).unwrap();
    let invalid = invoke(p, &flags);
    assert!(!invalid.status.success());
    assert!(String::from_utf8_lossy(&invalid.stderr).contains("bool"));
}
