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
fn bound_nominal_policy_drives_cash_tax_reports_and_paired_resources() {
    nominal_policy(false);
}
#[test]
fn accounted_reference_flows_through_shared_plan_check_worker_and_cache() {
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
        "--emit_household_resources",
        "--emit_goal_scorecard",
        "--emit_per_path",
        "--goal_scores_per_path_csv",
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
    assert_eq!(
        selected[0]["household_resources"],
        output[2]["household_resources"]
    );
    assert_eq!(selected[0]["goal_scorecard"], output[2]["goal_scorecard"]);
    assert!(selected[0]["monthly_profile"].is_array());
    assert!(p.join("selected.csv").exists());
    assert!(p.join("selected-monthly.csv").exists());
    std::fs::write(
        p.join("selected-output.json"),
        serde_json::to_vec(&selected[0]).unwrap(),
    )
    .unwrap();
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
        let resources = &row["household_resources"];
        assert_eq!(resources["numeraire"], "real_usd");
        let paths = resources["paths"].as_array().unwrap();
        assert_eq!(paths.len(), 2);
        for path in paths {
            assert_eq!(path["world_id"], path["seed"]);
            let observation = &path["observation"];
            assert!(observation["spending_pv_usd"].is_number());
            assert!(observation["estate_pv_usd"].is_number());
            assert!(observation["essential_shortfall_usd"].is_number());
            assert_eq!(observation["goal_scores"].as_array().unwrap().len(), 1);
            assert_eq!(observation["goal_funded_usd"].as_array().unwrap().len(), 1);
            assert_eq!(
                observation["details"].get("tax_periods"),
                Some(&Value::Null)
            );
        }
    }
    assert_eq!(output[0]["per_path"], output[1]["per_path"]);
    assert_eq!(
        output[0]["household_resources"],
        output[1]["household_resources"]
    );
    // Equal proceeds and fees, different exact-lot basis: the live tax engine
    // must preserve the resulting difference through household outcomes.
    assert_ne!(
        output[2]["household_resources"],
        output[3]["household_resources"]
    );
    let audit: Value =
        serde_json::from_slice(&std::fs::read(p.join("audit/tax.noop.json")).unwrap()).unwrap();
    assert_eq!(audit.as_array().unwrap().len(), 2);
    for path in audit.as_array().unwrap() {
        assert!(!path["years"].as_array().unwrap().is_empty());
        for year in path["years"].as_array().unwrap() {
            assert_eq!(year["accounting"], "source_date_nominal");
            assert!(year["table_indices"]["us"].as_str().is_some());
            assert!(year["table_indices"]["ca"].as_str().is_some());
            assert!(year["assessment_valuation"].is_object());
            assert!(year["cash_paid_nominal_usd"].as_str().is_some());
        }
    }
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
from pathlib import Path
from tools.comparison.native import template, export
from tools.comparison.native_audit import audit
from tools.comparison.contract import pair
receipt = json.loads(Path('scores.original.csv.provenance.json').read_text())
design = dict(reference='original', candidate='alternative', world_ids=[3217,3218],
    request=json.loads(Path('trades.json').read_text()),
    goals=[dict(id=k,label=k,score_definition=v) for k,v in receipt['compatibility']['goals'].items()])
validation = json.loads(Path('validation.json').read_text())
packet = export(Path('.'), design, template(validation, design))
a,b,goals = pair(packet, 'original', 'alternative')
assert len(a)==2 and len(b)==2 and a!=b and goals==['travel']
assert audit(Path('.'), design, validation)['status']=='pass'
assert receipt['binding']['investment_accounting']['annual_tax_aggregation']=='source_date_nominal'
assert receipt['binding']['investment_accounting']['tax_reference_validated'] is False
"#]).output().unwrap();
    assert!(
        adapter.status.success(),
        "{}",
        String::from_utf8_lossy(&adapter.stderr)
    );
    // Plan/Check can ask the same evaluator for complete household outcomes
    // without inventing an opening trade. The source book is identical here.
    let plan_preflight = rows(invoke(
        p,
        &[
            "--market_deck",
            "global-developed-with-housing",
            "--emit_goal_scorecard",
            "--goal_scores_per_path_csv",
            "plan-preflight.csv",
            "--emit_household_resources",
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
            "--emit_goal_scorecard",
            "--goal_scores_per_path_csv",
            "plan-scores.csv",
            "--emit_household_resources",
            "--emit_per_path",
        ],
    ));
    assert_eq!(planning.len(), 1);
    assert_eq!(planning[0]["household_accounting"], accounting);
    assert_eq!(
        planning[0]["household_resources"]["paths"],
        output[0]["household_resources"]["paths"]
    );
    let planning_receipt: Value =
        serde_json::from_slice(&std::fs::read(p.join("plan-scores.csv.provenance.json")).unwrap())
            .unwrap();
    assert_eq!(
        planning_receipt["binding"]["household_accounting"],
        accounting
    );
    assert_eq!(
        planning[0]["household_resources"]["worlds"],
        planning_receipt["compatibility"]["worlds"]
    );
    assert_eq!(
        planning[0]["household_resources"]["execution_authority"],
        false
    );
    // Check's spending profile is extracted in the same pass, without changing
    // household outcomes or rerunning another accounting implementation.
    let combined = rows(invoke(
        p,
        &[
            "--market_deck",
            "global-developed-with-housing",
            "--emit_goal_scorecard",
            "--goal_scores_per_path_csv",
            "plan-profile-scores.csv",
            "--emit_household_resources",
            "--emit_monthly_profile",
            "--emit_per_path",
        ],
    ));
    assert_eq!(combined.len(), 1);
    assert_eq!(
        combined[0]["household_resources"],
        planning[0]["household_resources"]
    );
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
    for (name, value) in [
        ("plan-output.json", &planning[0]),
        ("profile-output.json", &combined[0]),
        ("plan-validation.json", &plan_preflight[0]),
    ] {
        std::fs::write(p.join(name), serde_json::to_vec(value).unwrap()).unwrap();
    }
    let planning_adapter = Command::new("python3").current_dir(p)
        .env("NATIVE_BIN", env!("CARGO_BIN_EXE_finplan"))
        .env("PYTHONPATH", Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().parent().unwrap())
        .args(["-c", r#"
import json, os, shutil, tempfile
from pathlib import Path
from tools.comparison.native_audit import audit_policy
validation = json.loads(Path('plan-validation.json').read_text())
for output, prefix in [('plan-output.json', 'plan-scores.csv'), ('profile-output.json', 'plan-profile-scores.csv')]:
    with tempfile.TemporaryDirectory(dir='.') as directory:
        root = Path(directory)
        shutil.copyfile(output, root/'score.jsonl')
        shutil.copyfile(prefix, root/'scores.csv')
        shutil.copyfile(prefix+'.provenance.json', root/'scores.csv.provenance.json')
        checked = audit_policy(root, validation, [3217,3218])
        assert checked['status']=='pass' and checked['recommendation_eligible'] is False

# The same bounded worker used by Optimize also runs standalone Plan/Check
# policies. It retains the monthly paths and audits cached results on read.
from tools.trades import native_jobs
trial = json.loads(Path('trial.json').read_text())
source = trial['params']['own_source']
inputs = native_jobs.policy_inputs(dict(schema_version=1, kind='conditional_native_policy_inputs',
    recommendation_eligible=False, bundle_sha256='a'*64, policies=[dict(life='synthetic',
    plan=source['path'], plan_fingerprint=source['fingerprint'], strategy=trial['strategy'], params=trial['params'])]))
settings = dict(market_deck='global-developed-with-housing', global_safe_asset='nominal-bill',
                sequencer='proportional', lifecycle_template=None, security_risk=None, tail_alpha=.1)
binding = native_jobs.preflight(inputs, os.environ['NATIVE_BIN'], settings, [3217,3218], 'policy-worker',
                                phase='synthetic', excluded_worlds=[], batch_size=2)
assert not Path('policy-worker/outcomes.json').exists()
result = native_jobs.run('policy-worker')
root, checked_binding, checked_inputs, checked_result = native_jobs.completed_policy('policy-worker')
assert binding == checked_binding and inputs == checked_inputs and result == checked_result
batch = root/result['outcomes']['synthetic'][0]['directory']
assert not (batch/'trades.json').exists()
actual = native_jobs.rows(batch/'score.jsonl')[0]
assert actual['household_resources'] == json.loads(Path('plan-output.json').read_text())['household_resources']
from tools.trades.native_results import policy_lives
life, = policy_lives('policy-worker')
assert [p['world_id'] for p in life['paths']] == [3217,3218]
for p, native in zip(life['paths'], actual['household_resources']['paths'], strict=True):
    o = native['observation']
    assert p['resources_usd'] == o['resources_usd'] and p['details'] == o['details']
    assert len(p['flexible_spending_periods']) == p['lifespan_months']
    assert list(p['goal_funded_usd'].values()) == o['goal_funded_usd']
    essentials = o['details']['essential_periods']
    assert [e['month'] for e in essentials] == list(range(o['lifespan_months']))
    assert abs(sum(e['shortfall_usd'] for e in essentials)-o['essential_shortfall_usd']) < .01
    annual, = o['goal_funding_by_year']
    assert annual['goal'] == 'travel' and annual['unit'] == 'real_usd'
    assert not annual['overlapping_credit']
    assert abs(sum(y['funded'] for y in annual['years'])-o['goal_funded_usd'][0]) < .01
    assert o['details']['goal_periods'] is None # annual aggregates are not monthly payment detail
assert life['goals'][0]['funding_unit'] == 'real_usd'
monthly = batch/'monthly.csv'
saved = monthly.read_text()
monthly.write_text(saved+'tampered\n')
try:
    native_jobs.completed_policy('policy-worker')
    raise AssertionError('Changed monthly evidence was accepted')
except ValueError:
    pass
finally:
    monthly.write_text(saved)
assert native_jobs.completed_policy('policy-worker')[3] == result
# A different cache directory must preserve the native admission identity.
# Existing complete evidence is reusable; a cache read generates no futures.
from tools.runs import native_policy_cache
cached = Path('native-cache')/binding['content_sha256']
shutil.copytree(root, cached)
exported = dict(schema_version=1, kind='conditional_native_policy_inputs',
    recommendation_eligible=False, bundle_sha256='a'*64, policies=[dict(life='synthetic',
    plan=source['path'], plan_fingerprint=source['fingerprint'], strategy=trial['strategy'], params=trial['params'])])
invocations = []
original_invoke = native_jobs.invoke
def observe_invoke(args, output):
    invocations.append(args)
    return original_invoke(args, output)
native_jobs.invoke = observe_invoke
receipt = native_policy_cache.evaluate(exported, os.environ['NATIVE_BIN'], settings, [3217,3218],
    'native-cache', phase='synthetic', excluded_worlds=[], batch_size=2)
assert receipt['cache_hit'] and receipt['computed_lives'] == []
cached_life, = native_policy_cache.observations(receipt)
assert cached_life == life
assert len(invocations) == 1 and '--validate_only' in invocations[0]
native_jobs.invoke = original_invoke
from copy import deepcopy
from tools.runs import native_check
allowance_export = deepcopy(exported)
allowance_export['policies'][0]['params']['spending'] = 'tpaw'
display = dict(as_of='2026-10-05',
    cad_usd=trial['params']['accounting']['currency']['initial_cad_to_usd'],
    lives=[dict(id='synthetic', title='Synthetic', fingerprint=source['fingerprint'])])
evaluation = dict(settings=settings, worlds=[3217,3218], phase='synthetic', excluded_worlds=[])
check = native_check.evaluate(dict(planned_spending=exported, tpaw=allowance_export),
    display, os.environ['NATIVE_BIN'], evaluation, 'native-cache', context_id='synthetic',
    chain=[], allow_compute=True)
assert check['kind'] == 'conditional_check' and check['execution_authority'] is False
assert check['paths_per_case'] == 2 and not check['cache_hit']
planned_case, = check['alternatives'][0]['cases']
allowance_case, = check['alternatives'][1]['cases']
assert planned_case['opening']['funded_paths'] == allowance_case['opening']['funded_paths'] == 2
assert allowance_case['opening']['extra_after_scheduled_usd']['mean'] > planned_case['opening']['extra_after_scheduled_usd']['mean']
assert planned_case['months'][0]['alive_paths'] == 2
assert planned_case['annual_essentials']['paths'] == 2
assert planned_case['annual_essentials']['threshold_fraction'] == .01
invocations.clear()
native_jobs.invoke = observe_invoke
again = native_check.evaluate(dict(planned_spending=exported, tpaw=allowance_export),
    display, os.environ['NATIVE_BIN'], evaluation, 'native-cache', context_id='synthetic', chain=[])
assert again['cache_hit'] and again['alternatives'] == check['alternatives']
assert len(invocations) == 2 and all('--validate_only' in args for args in invocations)
native_jobs.invoke = original_invoke
try:
    native_jobs.run('policy-worker')
    raise AssertionError('Completed worlds were generated again')
except FileExistsError:
    pass

# An exact published basket uses the same worker/cache and original worlds.
# Changing only that basket cannot reuse the untraded policy observations.
opening_request = json.loads(Path('trades.json').read_text())
opening_request['candidates'] = [c for c in opening_request['candidates'] if c['id']=='original']
opening = dict(recommendation_id='b'*64, candidate_id='original', request=opening_request)
try:
    native_policy_cache.evaluate(exported, os.environ['NATIVE_BIN'], settings, [3217,3218],
        'native-cache', phase='synthetic', excluded_worlds=[], batch_size=2, opening=opening)
    raise AssertionError('Untraded policy cache answered a published basket')
except native_policy_cache.CalculationRequired:
    pass
selected_receipt = native_policy_cache.evaluate(exported, os.environ['NATIVE_BIN'], settings, [3217,3218],
    'native-cache', phase='synthetic', excluded_worlds=[], batch_size=2, opening=opening, allow_compute=True)
selected_life, = native_policy_cache.observations(selected_receipt)
assert selected_life['opening'] == opening
paired_arm = json.loads(Path('selected-output.json').read_text())
for p, native in zip(selected_life['paths'], paired_arm['household_resources']['paths'], strict=True):
    assert p['resources_usd'] == native['observation']['resources_usd']
    assert p['spending_pv_usd'] == native['observation']['spending_pv_usd']
    assert len(p['flexible_spending_periods']) == p['lifespan_months']
selected_check = native_check.evaluate(dict(planned_spending=exported, tpaw=allowance_export),
    display, os.environ['NATIVE_BIN'], evaluation, 'native-cache', context_id='synthetic',
    chain=[], opening=opening, allow_compute=True)
assert selected_check['recommendation_id'] == opening['recommendation_id']
assert selected_check['source_receipts'] != check['source_receipts']
invocations.clear()
native_jobs.invoke = observe_invoke
selected_again = native_check.evaluate(dict(planned_spending=exported, tpaw=allowance_export),
    display, os.environ['NATIVE_BIN'], evaluation, 'native-cache', context_id='synthetic', chain=[], opening=opening)
assert selected_again['cache_hit'] and selected_again['alternatives'] == selected_check['alternatives']
assert len(invocations) == 2 and all('--validate_only' in args for args in invocations)
native_jobs.invoke = original_invoke
"#]).output().unwrap();
    assert!(
        planning_adapter.status.success(),
        "{}",
        String::from_utf8_lossy(&planning_adapter.stderr)
    );
    let missing_receipt = invoke(p, &["--emit_goal_scorecard", "--emit_household_resources"]);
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
        "--emit_goal_scorecard",
        "--goal_scores_per_path_csv",
        "allowance-scores.csv",
        "--emit_household_resources",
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
    for (planned_path, allowance_path) in planning[0]["household_resources"]["paths"]
        .as_array()
        .unwrap()
        .iter()
        .zip(
            allowance[0]["household_resources"]["paths"]
                .as_array()
                .unwrap(),
        )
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
        allowance[0]["household_resources"]["worlds"],
        planning[0]["household_resources"]["worlds"]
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
