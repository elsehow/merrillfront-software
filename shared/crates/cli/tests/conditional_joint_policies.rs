//! Joint allocation/basket transport through the real native scorer. Synthetic
//! futures only; this is neither a household study nor recommendation authority.
#[path = "support/worker_python.rs"]
mod worker_python;

use serde_json::{Value, json};
use std::{path::Path, process::Command};

fn run(root: &Path, validate: bool) -> std::process::Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_finplan"));
    command
        .current_dir(root)
        .env("RAYON_NUM_THREADS", "2")
        .args([
            "score",
            "--plan",
            "plan.yaml",
            "--trial",
            "trial.json",
            "--opening_trades",
            "trades.json",
            "--market_deck",
            "global-developed-with-housing",
            "--offline_conditional_comparison",
            "--conditional_policies",
            "policies.json",
            "--emit_goal_scorecard",
            "--goal_scores_per_path_csv",
            "scores.csv",
            "--opening_audit_dir",
            "audit",
        ]);
    if validate {
        command.arg("--validate_only");
    }
    command.output().unwrap()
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
fn paired_nominal_paths_execute_and_bind_each_baskets_declared_allocation() {
    let dir = tempfile::tempdir().unwrap();
    let p = dir.path();
    std::fs::write(p.join("lots.csv"), "Symbol,Quantity,PositionValue,CostBasisMoney,OpenDateTime,HoldingPeriodDateTime,AssetClass\nVTI,1000,1000000,1000000,20200102;120000,20200102;120000,STK\n").unwrap();
    std::fs::write(
        p.join("plan.yaml"),
        r#"
evaluation_date: 2026-01-01
tax: proportional
members: [{name: alice, birth_year: 1917, sex: female}]
accounts: [{name: broker, owner: alice, type: taxable, lots_file: lots.csv}]
income: []
expenses:
  essential: [{name: rent, amount_per_yr: 12000, end_year: 2028}]
  flexible: [{name: travel, amount_per_yr: 1200, end_year: 2028}]
goals:
  - id: travel
    priority: 1
    jnd: 0.05
    unit: {kind: fraction_of_cost_funded}
    binds: [{lines: [travel]}]
opening_tax_year:
  as_of: 2026-01-01
  provenance: synthetic fixture
  income: []
  tax_paid_usd: {value: 0, low: 0, high: 0, provenance: fixture}
  tax_paid_cad: {}
  remaining_income: {}
"#,
    )
    .unwrap();
    let plan = p.join("plan.yaml");
    let loaded = plan_loader::load_plan(&plan).unwrap();
    let n = sim::horizon::horizon_from_log(&loaded.log).len_months as usize;
    // This tests orchestration, pairing and exact execution, not longevity
    // calibration. Bound every scout/sensitivity/confirmation to a short life.
    assert!(
        (2..=24).contains(&n),
        "joint worker fixture must stay short"
    );
    let forecast = json!({"income":vec![0.;n],"essential":vec![1000.;n],"flexible":vec![100.;n]});
    let accounting = json!({"schema_version":1,
        "lot_selection":"us_highest_basis_within_security",
        "currency":{"initial_cad_to_usd":0.73,"expected_us_inflation_annual":0.02,"expected_ca_inflation_annual":0.025},
        "tax_tables":{"opening_year":2026,"opening_index":{"us":"1","ca":"1"}}});
    let market = sim::market_forecast::GlobalForecast::household();
    let moments = market.opening_moments().unwrap();
    let params = json!({"schema_version":2,"accounted_reference":true,"market_forecast":market,"accounting":accounting,"expected_wealth_usd":1000000.,
        "assumptions":{"gamma":0.79,"stock_monthly":moments.stock_monthly,"bond_monthly":moments.bond_monthly,"stock_annual_log_variance":moments.stock_annual_log_variance},
        "own_source":{"path":plan,"fingerprint":plan_loader::plan_fingerprint(&plan).unwrap()},
        "own":forecast,"shared":[{"until_month":n/2,"held_stock":0.6,"forecast":forecast}]});
    let trial =
        json!({"strategy":"conditional-plan","params":params,"seeds":[991,992],"tail_alpha":0.1});
    std::fs::write(p.join("trial.json"), serde_json::to_vec(&trial).unwrap()).unwrap();
    let request = json!({"schema_version":2,"account":"broker","as_of":"2026-01-01","source_revision":"a".repeat(64),"cash_usd":0,"cad_per_usd":1.5,
        "lots":[{"symbol":"VTI","quantity":1000,"value_usd":1000000,"basis_usd":1000000,"basis_cad":1000000./0.73,"acquired":"2020-01-02"}],
        "candidates":[{"id":"baseline","sales":[],"buys":[],"fees_usd":0},{"id":"alternative","sales":[],"buys":[],"fees_usd":0}]});
    std::fs::write(p.join("trades.json"), serde_json::to_vec(&request).unwrap()).unwrap();
    let mut alternative = params.clone();
    alternative["shared"][0]["held_stock"] = json!(0.2);
    let mut policies = json!({"schema_version":1,"policies":[
        {"id":"hold","params":params},{"id":"baseline","params":params},{"id":"alternative","params":alternative}]});
    let write = |v: &Value| {
        std::fs::write(p.join("policies.json"), serde_json::to_vec(v).unwrap()).unwrap()
    };
    write(&policies);
    let validation = rows(run(p, true));
    assert_eq!(validation.len(), 3);
    assert!(!p.join("scores.hold.csv").exists());
    for row in &validation {
        assert_eq!(row["worlds_generated"], 0);
        assert_eq!(row["execution_authority"], false);
        assert_eq!(
            row["provenance"]["binding"]["household_accounting"],
            accounting
        );
    }
    let receipts: Vec<_> = validation.iter().map(|r| &r["provenance"]).collect();
    for key in [
        "binding",
        "compatibility",
        "engine",
        "household",
        "futures",
        "scoring",
    ] {
        assert_eq!(receipts[0][key], receipts[2][key], "{key}");
    }
    let decision = |i: usize| &receipts[i]["decision"]["joint_intervention"];
    assert_eq!(
        decision(0)["policy_frame_sha256"],
        decision(2)["policy_frame_sha256"]
    );
    assert_eq!(decision(0)["set_sha256"], decision(2)["set_sha256"]);
    assert_ne!(
        decision(0)["intervention_sha256"],
        decision(2)["intervention_sha256"]
    );
    let output = rows(run(p, false));
    assert_eq!(output.len(), 3);
    assert_eq!(
        output[0]["accounted_reference"],
        output[1]["accounted_reference"]
    );
    assert_ne!(
        output[0]["accounted_reference"]["input_sha256"],
        output[2]["accounted_reference"]["input_sha256"],
        "changing the adopted continuation must change its reference identity"
    );
    assert_ne!(
        output[0]["accounted_reference"]["observation_sha256"],
        output[2]["accounted_reference"]["observation_sha256"]
    );
    for (i, id) in ["hold", "baseline", "alternative"].iter().enumerate() {
        let mut saved: Value = serde_json::from_slice(
            &std::fs::read(p.join(format!("scores.{id}.csv.provenance.json"))).unwrap(),
        )
        .unwrap();
        // Completed evidence adds hashes of files that do not exist at preflight.
        for key in ["retained_scores", "retained_trace", "accounted_reference"] {
            assert!(saved.as_object_mut().unwrap().remove(key).is_some());
        }
        fn differences(a: &Value, b: &Value, path: &str, out: &mut Vec<String>) {
            if a == b {
                return;
            }
            if let (Some(a), Some(b)) = (a.as_object(), b.as_object()) {
                let keys: std::collections::BTreeSet<_> = a.keys().chain(b.keys()).collect();
                for key in keys {
                    differences(
                        a.get(key).unwrap_or(&Value::Null),
                        b.get(key).unwrap_or(&Value::Null),
                        &format!("{path}/{key}"),
                        out,
                    );
                }
            } else {
                out.push(path.to_owned());
            }
        }
        let mut changed = vec![];
        differences(&saved, receipts[i], "", &mut changed);
        assert!(changed.is_empty(), "changed provenance: {changed:?}");
        let trace = std::fs::read_to_string(p.join(format!("audit/trace.{id}.csv"))).unwrap();
        let mut lines = trace.lines();
        // Native diagnostic columns and values here are unquoted scalars.
        let column = lines
            .next()
            .unwrap()
            .split(',')
            .position(|h| h == "equity_fraction")
            .unwrap();
        let equity: f64 = lines
            .next()
            .unwrap()
            .split(',')
            .nth(column)
            .unwrap()
            .parse()
            .unwrap();
        assert!((equity - if i < 2 { 0.6 } else { 0.2 }).abs() < 1e-6);
    }
    let worlds = |i: usize| {
        output[i]["household_resources"]["paths"]
            .as_array()
            .unwrap()
            .iter()
            .map(|r| {
                (
                    r["world_id"].clone(),
                    r["observation"]["lifespan_months"].clone(),
                )
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(worlds(0), worlds(2));
    assert_ne!(
        output[0]["household_resources"],
        output[2]["household_resources"]
    );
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
    let python_source = p.join("python-code");
    worker_python::snapshot_worker_python(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap(),
        &python_source,
    );
    let adapter = Command::new("python3").current_dir(p)
        .env("NATIVE_JOB_BIN", env!("CARGO_BIN_EXE_finplan"))
        .env("PYTHONPATH", python_source)
        .args(["-c", r#"
import json
from pathlib import Path
from tools.comparison import native, joint_native
from tools.comparison.contract import pair
validation=json.loads(Path('validation.json').read_text())
receipt=validation[0]['provenance']
design=dict(reference='baseline',candidate='alternative',world_ids=[991,992],
    request=json.loads(Path('trades.json').read_text()),
    goals=[dict(id=k,label=k,score_definition=v) for k,v in receipt['compatibility']['goals'].items()],
    scenario_inputs=dict(conditional_policy_set_sha256=receipt['decision']['joint_intervention']['set_sha256']))
try: native.template(validation,design)
except ValueError: pass
else: raise AssertionError('fixed-policy adapter admitted different policies')
template=joint_native.template(validation,design)
packet=joint_native.export(Path('.'),design,template)
a,b,_=pair(packet,'baseline','alternative')
assert len(a)==2 and a!=b
changed=json.loads(json.dumps(validation))
changed[2]['provenance']['binding']['account_continuation'][0]['owner']='somebody else'
try: joint_native.template(changed,design)
except ValueError: pass
else: raise AssertionError('changed account rules admitted')
design['scenario_inputs']['conditional_policy_set_sha256']='0'*64
try: joint_native.template(validation,design)
except ValueError: pass
else: raise AssertionError('undeclared policy set admitted')

# The real coordinator preflights all worlds before two bounded native batches.
# Use only synthetic worlds; no household or reserved study futures.
import os
from tools.trades import native_jobs
from tools.trades.identity import digest
trial=json.loads(Path('trial.json').read_text())
trial.pop('seeds'); trial.pop('tail_alpha')
inputs=dict(schema_version=1,kind='selected_life_joint_inputs',selected=['fixture'],
    request=json.loads(Path('trades.json').read_text()),reference='baseline',
    arm_roots=dict(hold='60',baseline='60',alternative='20'),
    jobs=[dict(life='fixture',plan=str(Path('plan.yaml').resolve()),trial=trial,
        conditional_policies=json.loads(Path('policies.json').read_text()))],
    recommendation_eligible=False,execution_authority=False)
inputs['inputs_id']=digest(inputs)
settings=dict(market_deck='global-developed-with-housing',global_safe_asset='nominal-bill',
    sequencer='proportional',security_risk=None,lifecycle_template=None,tail_alpha=.1)
binding=native_jobs.preflight(inputs,os.environ['NATIVE_JOB_BIN'],settings,[991,992,993,994],
    Path('joint-run'),phase='synthetic',excluded_worlds=[1000],batch_size=2)
assert binding['batches']==[[991,992],[993,994]]
assert not list(Path('joint-run').rglob('scores.*.csv'))
result=native_jobs.run(Path('joint-run'))
artifact=result['outcomes']['fixture']['alternative']
packet=json.loads((Path('joint-run')/artifact['path']).read_text())
assert packet['content_sha256']==artifact['content_sha256']
a,b,_=pair(packet,'baseline','alternative')
assert [p['world_id'] for p in a]==[991,992,993,994]
assert len(b)==4 and packet['sample_status']=='synthetic'
assert result['personal_life_probabilities'] is None
assert result['execution_authority'] is False
from tools.trades import native_choice
from tools.runs import native_plan
case=native_choice.load_run(Path('joint-run'))
for chosen in ('baseline','alternative'):
    projection=native_plan.from_case(case,chosen)
    assert set(projection)=={'fixture'}
    assert projection['fixture']['paths']==4
    assert projection['fixture']['evidence']['candidate_id']==chosen
    assert projection['fixture']['detail'] is None
    assert projection['fixture']['goals'][0]['mean_score'] >= 0
screen=native_choice.screen(Path('joint-run'))
comparison=screen['comparisons']['fixture']['alternative']
assert comparison['kind']=='native_resource_pair_comparison'
assert comparison['claim_eligibility']['same_opening_securities'] is True
assert comparison['claim_eligibility']['same_continuation'] is False
assert comparison['claim_eligibility']['changed_exposure_calibration_required'] is True
assert screen['provisional_id']=='baseline' and screen['execution_authority'] is False
try: native_choice.screen(Path('joint-run'))
except FileExistsError: pass
else: raise AssertionError('exploration was silently selected again')
changed_path=Path('joint-run/life-000/trades.json')
changed_request=json.loads(changed_path.read_text())
changed_request['candidates'][0]['fees_usd']=1
changed_path.write_text(json.dumps(changed_request))
try: native_choice.compare_run(Path('joint-run'))
except ValueError: pass
else: raise AssertionError('changed staged basket reached the comparator')
try: native_jobs.run(Path('joint-run'))
except FileExistsError: pass
else: raise AssertionError('bound evaluation silently reran')

# A genuine matched-policy/matched-security fee saving goes through exploratory
# native selection and a new paired roster. This is still a synthetic fixture.
from copy import deepcopy
matched=deepcopy(inputs)
matched['arm_roots']['alternative']='60'
for candidate in matched['request']['candidates']:
    candidate['sales']=[dict(lot=0,fraction=.001)]
    candidate['fees_usd']=100 if candidate['id']=='baseline' else 1
for policy in matched['jobs'][0]['conditional_policies']['policies']:
    policy['params']=deepcopy(matched['jobs'][0]['trial']['params'])
matched.update(context_id='a'*64,broker_book_sha256='synthetic-book',selection_id='synthetic-selection')
matched['broker_proposals']=dict(schema_version=1,kind='joint_broker_proposals',
    context_id=matched['context_id'],broker_book_sha256='synthetic-book',selected=['fixture'],
    opening_request=deepcopy(matched['request']),reference='baseline',arm_roots=matched['arm_roots'],
    families={'60':dict(candidate_ids=dict(baseline='baseline',reference='alternative'),mandate=dict(cash_minimum_usd=0,bond_floor_usd=0,
        symbol_exposures=dict(VTI=dict(US=1)),allocation_anchor=dict(US=999000),
        allocation_tolerances=dict(baseline={},alternative={}),restricted_loss_lots=[],blocked_buy_symbols=[]),
        proposals=dict(configured_cash_minimum_usd=0,excluded=[],candidates=[dict(id=c['id']) for c in matched['request']['candidates']]))})
matched['broker_proposals']['proposal_id']=digest(matched['broker_proposals'])
matched.pop('inputs_id'); matched['inputs_id']=digest(matched)
from tools.trades import native_risk, native_search
risk_models={}
for scale in native_risk.SCALES:
    model=Path(f'risk-{scale}.json').resolve()
    model.write_text(json.dumps(dict(schema_version=1,method='empirical-relative-gross-core-bootstrap-v2',
        calibrated_on='2026-01-01',block_months=3,months=[str(i) for i in range(24)],
        securities={symbol:[1.]*24 for symbol in ['VT','SYNTH_STOCKS','VTI']},
        provenance=dict(synthetic=True,residual_scale=scale))))
    risk_models[scale]=model
try: native_search.prepare(matched,os.environ['NATIVE_JOB_BIN'],settings,risk_models,
    [991,992],[992,995],[1000],Path('bad-search'))
except ValueError: pass
else: raise AssertionError('confirmation reused exploration')
assert not Path('bad-search').exists()
import shutil
source_engine=Path('source-finplan')
shutil.copyfile(os.environ['NATIVE_JOB_BIN'],source_engine)
prepared=native_search.prepare(matched,source_engine,settings,risk_models,
    [991,992],[995,996],[1000],Path('fee-search'))
assert prepared['maximum_path_evaluations']==dict(scout=6,maximum_exploration=42,maximum_confirmation=18)
assert not list(Path('fee-search').rglob('scores.*.csv'))
for case in prepared['cases'].values():
    folder=Path(case['directory'])
    assert json.loads((folder/'executable.json').read_text())['valid'] is True
# A build/input refresh cannot mutate the bound historical experiment.
# Its result still has no permission to publish against changed live inputs.
source_engine.write_text('a later build')
for source in risk_models.values(): source.write_text('a later calibration')
centers=[]
def refine(bound_inputs,center):
    assert bound_inputs==matched
    centers.append(center)
    assert center=='alternative', center
    broker=deepcopy(matched['broker_proposals'])
    # Synthetic same-security execution improvement exercises the extension
    # boundary; real broker lot materialization has separate execution tests.
    original=next(c for c in broker['opening_request']['candidates'] if c['id']==center)
    broker['opening_request']['candidates'].append(dict(original,id='refined',fees_usd=0))
    broker['arm_roots']['refined']='60'
    family=broker['families']['60']
    family['candidate_ids']['lot_refine']='refined'
    family['mandate']['allocation_tolerances']['refined']={}
    family['proposals']['candidates'].append(dict(id='refined'))
    broker['refinement']=dict(parent_proposal_id=broker['proposal_id'],source_id=center,rounds=1,limit=4,new_candidates=['refined'])
    broker.pop('proposal_id');broker['proposal_id']=digest(broker)
    return broker
result=native_search.run(Path('fee-search'),refine=refine)
assert centers==['alternative']
assert result['candidate']['id']=='refined' and result['root_label']=='60', result
assert result['reason']=='confirmed_native_resource_improvement'
assert result['selection_id']=='synthetic-selection'
assert result['execution_authority'] is False and result['recommendation_eligible'] is False
confirmed=json.loads(Path('fee-search/confirmation/confirmation.json').read_text())
assert confirmed['passed'] is True and confirmed['winner']=='refined', confirmed
assert result['confirmation_sha256']==confirmed['content_sha256']
assert all(report['passed'] for report in confirmed['cases'].values())
assert native_search.completed(Path('fee-search'))[3] == result
# A resealed display result cannot replace the confirmed exact basket.
from tools.comparison.contract import seal
bad=dict(result);bad['candidate']=dict(result['candidate'],fees_usd=123.)
Path('fee-search/result.json').write_text(json.dumps(seal(bad)))
try: native_search.completed(Path('fee-search'))
except ValueError: pass
else: raise AssertionError('a changed basket acquired publication authority')
Path('fee-search/result.json').write_text(json.dumps(result))
try: native_search.run(Path('fee-search'),refine=refine)
except FileExistsError: pass
else: raise AssertionError('complete native search silently reran')

"#]).output().unwrap();
    assert!(
        adapter.status.success(),
        "{}",
        String::from_utf8_lossy(&adapter.stderr)
    );
    // Even a valid alternative policy cannot silently change the frozen frame.
    policies["policies"][2]["params"]["assumptions"]["gamma"] = json!(1.2);
    write(&policies);
    let bad = run(p, true);
    assert!(!bad.status.success());
    assert!(bad.stdout.is_empty());
    assert!(String::from_utf8_lossy(&bad.stderr).contains("held shares only"));
}
