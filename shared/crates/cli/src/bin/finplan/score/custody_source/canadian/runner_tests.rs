//! Declared source evidence through the real paired conditional CLI and audit.
//! All inputs and world IDs are synthetic; no household/frozen study is read.
use super::*;
use crate::opening_trades::tests::with_native_source_fixture;
use clap::Parser;

#[derive(Parser)]
struct Cli {
    #[command(flatten)]
    score: crate::score::ScoreArgs,
}

#[test]
fn declared_policy_reaches_paired_conditional_scoring_and_tax_exports() {
    declared_policy_case(false, None, false, false);
}

#[test]
fn declared_policy_survives_multiyear_rebalancing_with_explicit_lot_selection() {
    declared_policy_case(true, None, false, false);
}

#[test]
fn assumed_basis_timing_runs_and_exports_its_actual_use() {
    declared_policy_case(true, Some(ASSUMED_CLOSE_METHOD), false, false);
}

#[test]
fn cad_cash_source_reaches_native_conditional_policy_and_reconciled_reports() {
    declared_policy_case(false, None, true, false);
}

#[test]
fn affiliated_recipient_contract_reaches_paired_conditional_scoring() {
    declared_policy_case(true, Some(AFFILIATED_CLOSE_METHOD), false, false);
}

#[test]
fn normalized_recipient_contract_reaches_paired_conditional_scoring() {
    declared_policy_case(true, Some(NORMALIZED_CLOSE_METHOD), false, false);
}

#[test]
fn labeled_retirement_custody_reaches_paired_conditional_scoring_and_exports() {
    declared_policy_case(true, Some(ASSUMED_CLOSE_METHOD), false, true);
}

fn declared_policy_case(
    multiyear_rebalance: bool,
    assumed_method: Option<&str>,
    cad_cash: bool,
    observed: bool,
) {
    let assumed = assumed_method.is_some();
    with_native_source_fixture(|original, mut request, source, plan| {
        let root = plan.parent().unwrap();
        let mut evidence = super::super::tests::evidence(&original, &source, root);
        let mut reports = serde_json::Map::new();
        for name in ["broker", "other"] {
            let mut report = super::super::tests::acquisition_report(&original, name);
            report["coverage"]["account_id"] = json!(format!("synthetic-{name}"));
            report["coverage"]["through_date"] = json!("2026-10-05");
            reports.insert(name.into(), report);
        }
        evidence["acquisition_history"] = Value::Object(reports);
        evidence["canadian_policy"] = super::tests::declaration(&original, &evidence);
        if assumed {
            evidence["canadian_policy"]["method"] = assumed_method.unwrap().into();
            // This closed synthetic household also buys the named bond
            // property. Declare its known scope, rather than treating the
            // timing assumption as permission to invent missing holdings.
            let properties: BTreeSet<String> = evidence["securities"]
                .as_object()
                .unwrap()
                .values()
                .flat_map(|account| {
                    account["lots"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .map(|lot| lot["property"]["identity"].as_str().unwrap().to_owned())
                        .chain(
                            account["purchase_properties"]
                                .as_object()
                                .unwrap()
                                .values()
                                .map(|property| property["identity"].as_str().unwrap().to_owned()),
                        )
                })
                .collect();
            let template = evidence["canadian_policy"]["scopes"][0].clone();
            evidence["canadian_policy"]["scopes"] = properties
                .into_iter()
                .map(|property| {
                    let mut scope = template.clone();
                    scope["property"] = property.into();
                    scope
                })
                .collect::<Vec<_>>()
                .into();
        }

        // Bound the entire real native run, including its adopted reference.
        // Keep spending outside the first replacement window, so this case can
        // actually exercise the supported undiminished-pool resolver.
        let yaml = std::fs::read_to_string(&plan)
            .unwrap()
            .replace(
                "birth_year: 1940",
                if multiyear_rebalance {
                    "birth_year: 1926"
                } else {
                    "birth_year: 1917"
                },
            )
            .replace(
                "amount_per_yr: 1200,",
                "amount_per_yr: 1200, start_year: 2027,",
            )
            .replace(
                "amount_per_yr: 600,",
                "amount_per_yr: 600, start_year: 2027,",
            )
            + "\ngoals:\n  - id: travel\n    priority: 1\n    jnd: 0.05\n    unit: {kind: fraction_of_cost_funded}\n    binds: [{lines: [travel]}]\n";
        let yaml = if observed {
            yaml.replacen(
                "income: []",
                "  - {name: roth, owner: alice, type: roth_ira, balance: 5000, retirement_facts: {confirmed_on: 2026-10-05, provenance: household_attestation, canadian_roth_election_filed: true}}\nincome: []",
                1,
            )
        } else {
            yaml
        };
        let yaml = if cad_cash {
            use domain::currency::{CAD, Currency, USD};
            let owner = original.expanded.accounts.as_ref().unwrap()[0]
                .owner
                .clone();
            let usd = 1000. / request.cad_per_usd;
            let mut yaml: serde_yaml::Value = serde_yaml::from_str(&yaml).unwrap();
            yaml["accounts"].as_sequence_mut().unwrap().push(serde_yaml::from_str(&format!(
                "{{name: cad-bank, owner: {owner}, type: cash, currency: cad, native_balance: 1000, balance: {usd}}}"
            )).unwrap());
            evidence["cad_cash"] = json!({"cad-bank": {
                "owner":owner,"reported_at":"2026-10-05","provenance":"synthetic bank investment ledger",
                "units_cad":Currency::<CAD>::from_f64(1000.), "cost_usd":Currency::<USD>::from_f64(100.),
                "basis_method":"consistent_pro_rata_bank_accounts","treatment":"section988_investment"
            }});
            serde_yaml::to_string(&yaml).unwrap()
        } else {
            yaml
        };
        std::fs::write(&plan, yaml).unwrap();
        let loaded = plan_loader::load_for_scoring(&plan, Some(root), None, 0, None).unwrap();
        if observed {
            evidence["observed_securities"] =
                json!({"roth":super::super::observed::tests::declaration(&loaded,root)});
        }
        let n = sim::horizon::horizon_from_log(&loaded.compiled.log).len_months as usize;
        assert_eq!(n, if multiyear_rebalance { 123 } else { 15 });
        evidence["household_inputs_sha256"] =
            json!(crate::score_provenance::inputs_sha256(&loaded.expanded, root).unwrap());
        request.candidates[0].fees_usd = 0.;
        request.candidates[0].buys[0].quantity = 50.;
        request.candidates[0].buys[0].value_usd = 5000.;
        let market = sim::market_forecast::GlobalForecast::household();
        let moments = market.opening_moments().unwrap();
        let currency = sim::currency_accounting::CurrencyPolicy::from_shared_calendar(
            1. / request.cad_per_usd,
            &market.columns(),
        )
        .unwrap();
        let forecast = json!({"income":vec![0.;n],
            "essential":(0..n).map(|m| if m<3 {0.} else {100.}).collect::<Vec<_>>(),
            "flexible":(0..n).map(|m| if m<3 {0.} else {50.}).collect::<Vec<_>>()});
        let mut trial = json!({"strategy":"conditional-plan","seeds":[42],"tail_alpha":0.1,
            "params":{"schema_version":2,"accounted_reference":true,"spending":"planned_spending",
                "expected_wealth_usd":22000. + if cad_cash { 1000. / request.cad_per_usd } else { 0. } + if observed {5000.} else {0.},"market_forecast":market,
                "assumptions":{"gamma":0.79,"stock_monthly":moments.stock_monthly,
                    "bond_monthly":moments.bond_monthly,"stock_annual_log_variance":moments.stock_annual_log_variance},
                "own_source":{"path":plan,"fingerprint":plan_loader::plan_fingerprint(&plan).unwrap()},
                "own":forecast,"shared":[{"until_month":n-1,"held_stock":1.,"forecast":forecast}],
                "accounting":{"schema_version":1,"currency":currency,
                    "tax_tables":{"opening_year":2026,"opening_index":{"us":"1","ca":"1"}}}}});
        if multiyear_rebalance {
            // Preserve the original closing-window assertion, then exercise
            // ten years of recurring sales, bond buys and tax settlement. This is
            // an explicit synthetic continuation, not a new default.
            trial["params"]["shared"] = json!([
                {"until_month":2,"held_stock":1.,"forecast":forecast},
                {"until_month":n-1,"held_stock":0.6,"forecast":forecast}
            ]);
            trial["params"]["accounting"]["lot_selection"] =
                json!("us_highest_basis_within_security");
        }
        let trial_path = root.join("trial.json");
        let request_path = root.join("request.json");
        let evidence_path = root.join("accounting.json");
        let score_path = root.join("scores.csv");
        let audit_path = root.join("audit");
        // Do not search for a seed that happens to survive the closing window.
        // This accounting fixture declares survival throughout its short run.
        let mortality_path = root.join("mortality.toml");
        let mut mortality = String::from(
            "[metadata]\nsource_id='synthetic-survival'\nsource_description='bounded accounting test only'\nsource_csv_path=''\nsource_csv_sha256=''\nconversion_date='2026-10-05'\nages_covered=[0,110]\nunits_q_x='annual probability'\n",
        );
        for sex in ["male", "female"] {
            mortality.push_str(&format!("\n[q_x.{sex}]\n"));
            for age in 0..=110 {
                mortality.push_str(&format!("{age}=0.0\n"));
            }
        }
        std::fs::write(&mortality_path, mortality).unwrap();
        for name in ["cpp_mortality_improvement.toml", "cpm_select_factors.toml"] {
            std::fs::copy(
                std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                    .join("../sim/data/mortality")
                    .join(name),
                root.join(name),
            )
            .unwrap();
        }
        for (path, value) in [
            (&trial_path, trial),
            (&request_path, serde_json::to_value(&request).unwrap()),
            (&evidence_path, evidence),
        ] {
            std::fs::write(path, serde_json::to_vec(&value).unwrap()).unwrap();
        }
        let args = Cli::try_parse_from([
            "test",
            "--plan",
            plan.to_str().unwrap(),
            "--trial",
            trial_path.to_str().unwrap(),
            "--mortality_table",
            mortality_path.to_str().unwrap(),
            "--opening_trades",
            request_path.to_str().unwrap(),
            "--opening_accounting",
            evidence_path.to_str().unwrap(),
            "--opening_audit_dir",
            audit_path.to_str().unwrap(),
            "--offline_conditional_comparison",
            "--emit_goal_scorecard",
            "--goal_scores_per_path_csv",
            score_path.to_str().unwrap(),
            "--market_deck",
            "global-developed-with-housing",
            "--global_safe_asset",
            "nominal-bill",
            "--fx_risk",
            "on",
            "--sequencer",
            if cad_cash {
                "tax-aware"
            } else {
                "proportional"
            },
            "--unemployment",
            "false",
            "--disability",
            "false",
        ])
        .unwrap()
        .score;
        crate::score::run(args.clone()).unwrap();
        let read = |name: &str| -> Value {
            serde_json::from_slice(&std::fs::read(root.join(name)).unwrap()).unwrap()
        };
        let hold = read("scores.hold.csv.provenance.json");
        let sold = read("scores.sell.csv.provenance.json");
        if observed {
            for receipt in [&hold, &sold] {
                let custody = &receipt["household"]["opening_accounting"]["observed_custody"];
                assert_eq!(
                    custody["accounts"]["roth"]["basis"]["kind"],
                    "modeled_estimate"
                );
                assert_eq!(custody["historical_coverage_established"], false);
                assert_eq!(custody["tax_treatment_inferred"], false);
                assert_eq!(custody["unbound_market_accounts"], json!([]));
            }
        }
        if cad_cash {
            for receipt in [&hold, &sold] {
                assert_eq!(
                    receipt["household"]["opening_accounting"]["cad_cash"],
                    read("accounting.json")["cad_cash"]
                );
            }
        }
        let policy = &hold["household"]["opening_accounting"]["canadian_finalization"];
        assert_eq!(policy["method"], assumed_method.unwrap_or(METHOD));
        assert_eq!(policy["recommendation_eligible"], false);
        assert_eq!(
            sold["household"]["opening_accounting"]["canadian_finalization"],
            *policy
        );
        assert_eq!(
            hold["compatibility"]["worlds"],
            sold["compatibility"]["worlds"]
        );
        assert_eq!(
            hold["decision"]["accounted_reference"],
            sold["decision"]["accounted_reference"]
        );
        for arm in ["hold", "sell"] {
            let tax = read(&format!("audit/tax.{arm}.json"));
            assert_eq!(tax[0]["seed"], 42);
            assert_eq!(
                tax[0]["us_replacement"]["mode"],
                sim::portfolio_state::US_REPLACEMENT_MATCHING_CONTRACT
            );
            assert_eq!(tax[0]["us_replacement"]["spousal_relationships"], 0);
            assert_eq!(
                tax[0]["us_replacement"]["inheritance_policy"],
                sim::portfolio_state::SPOUSAL_DEATH_LOSS_CONVENTION
            );
            assert_eq!(tax[0]["closed_inherited_losses"], json!([]));
            assert_eq!(tax[0]["us_replacement"]["assumptions_used"], json!([]));
            assert_eq!(
                tax[0]["canadian_finalization"]["mode"],
                "bound_window_policy"
            );
            assert_eq!(
                tax[0]["canadian_finalization"]["policy_sha256"],
                policy["sha256"]
            );
            assert_eq!(tax[0]["canadian_finalization"]["unbound_opening_sales"], 0);
            let years = tax[0]["years"].as_array().unwrap();
            assert!(!years.is_empty());
            assert!(
                years
                    .iter()
                    .all(|y| y["accounting"] == "source_date_nominal")
            );
            assert!(years.iter().any(|y| {
                y["year"] == 2026
                    && y["assessed_at"]
                        .as_str()
                        .is_some_and(|at| at.starts_with("2027-"))
            }));
            if multiyear_rebalance {
                if assumed {
                    assert!(
                        tax[0]["canadian_finalization_blocker"].is_null(),
                        "{}",
                        tax[0]["canadian_finalization_blocker"]
                    );
                    assert_eq!(
                        tax[0]["canadian_finalization"]["closed_unresolved_sales"],
                        0
                    );
                    let warnings = tax[0]["canadian_tax_assumptions"].as_array().unwrap();
                    assert!(!warnings.is_empty());
                    assert!(warnings.iter().all(|w| w["code"]
                        == sim::opening_sales::history::canadian_policy::TIMING_ASSUMPTION));
                } else {
                    assert_eq!(
                        tax[0]["canadian_finalization_blocker"]["reason"],
                        "intervening_pool_reduction_basis_timing"
                    );
                    assert_eq!(tax[0]["canadian_finalization_blocker"]["at"], "2026-12-01");
                    assert_eq!(tax[0]["canadian_tax_assumptions"], json!([]));
                }
                // The fixture survives through December 2036; the ordinary
                // settlement assessed during 2036 is for the preceding year.
                assert!(years.iter().any(|y| {
                    y["year"] == 2035
                        && y["assessed_at"]
                            .as_str()
                            .is_some_and(|at| at.starts_with("2036-"))
                }));
                // The native trace writer emits only numeric/unquoted fields.
                let trace =
                    std::fs::read_to_string(root.join(format!("audit/trace.{arm}.csv"))).unwrap();
                let mut lines = trace.lines();
                let headers: Vec<_> = lines.next().unwrap().split(',').collect();
                let year = headers.iter().position(|h| *h == "year").unwrap();
                let month = headers.iter().position(|h| *h == "month").unwrap();
                let rows: Vec<Vec<_>> = lines.map(|line| line.split(',').collect()).collect();
                assert_eq!(rows.len(), n);
                assert_eq!(rows.last().unwrap()[year], "2036");
                assert_eq!(rows.last().unwrap()[month], "12");
            }
            if arm == "sell" {
                use domain::currency::{CAD, Currency};
                use rust_decimal::Decimal;
                let completed = tax[0]["canadian_finalization_records"].as_array().unwrap();
                let opening = completed
                    .iter()
                    .filter(|r| r["source"]["at"] == "2026-10-05")
                    .collect::<Vec<_>>();
                assert_eq!(
                    opening.len(),
                    1,
                    "the actual opening sale must finalize once: {tax}"
                );
                let record = opening[0];
                assert_eq!(record["numeraire"], "nominal_cad");
                let gain: Currency<CAD> =
                    serde_json::from_value(record["source"]["gain"].clone()).unwrap();
                let denied: Currency<CAD> =
                    serde_json::from_value(record["assessment"]["denied_nominal_cad"].clone())
                        .unwrap();
                assert!(gain.amount() < Decimal::ZERO);
                assert_eq!(denied.amount(), -gain.amount());
                assert_eq!(record["assessment"]["tax_year"], 2026);
                assert_eq!(record["evidence"]["observed_through"], "2026-11-04");
                let deferred = record["treatment"]["destinations"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|d| {
                        serde_json::from_value::<Currency<CAD>>(d["amount"].clone())
                            .unwrap()
                            .amount()
                    })
                    .sum::<Decimal>();
                assert_eq!(deferred, denied.amount());
            }
        }
        // The same engine and declared worlds must not manufacture a completed
        // household window when one affiliated account's original history is
        // absent. Use separate output files, retaining the complete case.
        let mut missing = read("accounting.json");
        missing["acquisition_history"]
            .as_object_mut()
            .unwrap()
            .remove("other");
        let missing_path = root.join("missing-accounting.json");
        std::fs::write(&missing_path, serde_json::to_vec(&missing).unwrap()).unwrap();
        let mut args = args;
        args.opening_accounting = Some(missing_path);
        args.opening_audit_dir = Some(root.join("missing-audit"));
        args.goal_scores_per_path_csv = Some(root.join("missing-scores.csv"));
        crate::score::run(args).unwrap();
        let missing = read("missing-audit/tax.sell.json");
        let status = &missing[0]["canadian_finalization"];
        assert_eq!(status["mode"], "bound_window_policy");
        assert!(status["closed_unresolved_sales"].as_u64().unwrap() >= 1);
        assert_eq!(
            missing[0]["canadian_finalization_blocker"]["reason"],
            "incomplete_replacement_evidence"
        );
        assert!(missing[0]["canadian_finalization_blocker"]["transaction"].is_u64());
        let history = &missing[0]["canadian_finalization_blocker"]["missing_history"];
        assert_eq!(history["checkpoint"], "2026-10-05");
        assert!(
            history["accounts"]
                .as_object()
                .unwrap()
                .values()
                .any(|prefix| {
                    prefix["report"].is_null()
                        && prefix["gaps"] == json!([{"reason":"missing_report"}])
                })
        );
        let blocked = &missing[0]["canadian_finalization_blocker"];
        let groups = missing[0]["canadian_property_blockers"].as_array().unwrap();
        assert_eq!(
            groups
                .iter()
                .map(|g| g["pending_sales"].as_u64().unwrap())
                .sum::<u64>(),
            status["closed_unresolved_sales"].as_u64().unwrap()
        );
        let properties: std::collections::BTreeSet<_> = groups
            .iter()
            .map(|g| g["first"]["property"].as_str().unwrap())
            .collect();
        assert_eq!(properties.len(), groups.len());
        assert!(groups.iter().any(|g| &g["first"] == blocked));
        let completed = missing[0]["canadian_finalization_records"]
            .as_array()
            .unwrap();
        // Missing history still blocks this opening loss and later sales of
        // its original lot. It must not suppress independent bond accounting.
        assert!(completed.iter().all(|record| {
            record["source"]["transaction"] != blocked["transaction"]
                && (record["source"]["account"] != blocked["source"]["account"]
                    || record["source"]["lot"] != blocked["source"]["lot"])
        }));
        if multiyear_rebalance {
            assert!(
                !completed.is_empty(),
                "independent property accounting was stalled"
            );
        }
        let missing_provenance = read("missing-scores.sell.csv.provenance.json");
        assert_ne!(
            missing_provenance["household"]["opening_accounting"]["canadian_finalization"]["sha256"],
            policy["sha256"]
        );
        assert_eq!(
            missing_provenance["binding"]["investment_accounting"]["tax_reference_validated"],
            false
        );
        // Consume the actual native exports at the publication boundary, using
        // the same completion hashing as the batch runner. No extra MC draws.
        let repository = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();
        let checked = std::process::Command::new("python3")
            .current_dir(root)
            .env("PYTHONPATH", repository)
            .env("ASSUMED_TIMING", if assumed { "1" } else { "0" })
            .args(["-c", r#"
import json, os, shutil
from pathlib import Path
from tools.trades import native_jobs, native_tax_evidence
root=Path('execution-review').resolve()
folder=root/'life'
batch=folder/'batch-0000'
(batch/'audit').mkdir(parents=True)
validation=[]
for arm in ('hold','sell'):
    provenance=json.loads(Path(f'missing-scores.{arm}.csv.provenance.json').read_text())
    validation.append(dict(opening_trade=provenance['decision']['opening_trade'], provenance=provenance))
    shutil.copyfile(f'missing-audit/tax.{arm}.json', batch/'audit'/f'tax.{arm}.json')
(folder/'validation.jsonl').write_text(''.join(json.dumps(r)+'\n' for r in validation))
binding=dict(jobs=[dict(life='fixture', folder='life')], batches=[[42]], world_ids=[42])
inputs=dict(request=dict(candidates=[dict(id='sell')]))
completion=dict(execution_tax_files={'fixture':native_jobs.retain_execution_tax_files(root,validation,[(batch,[42])])})
case=(root,binding,inputs,completion)
report=native_tax_evidence.inspect({'actual_native':case})
assert report['paths_checked']==2
assert 'Native Canadian loss accounting has unresolved closed sales.' in report['blockers']
assert report['certifies_tax_scope'] is False
# Completion hashes must prevent a later edit from erasing the native blocker.
path=batch/'audit/tax.sell.json'
rows=json.loads(path.read_text())
rows[0]['canadian_finalization']['closed_unresolved_sales']=0
path.write_text(json.dumps(rows))
try: native_tax_evidence.inspect({'changed_native':case})
except ValueError as error: assert 'changed during review' in str(error)
else: raise AssertionError('changed native closing evidence was accepted')
# Review the successful native exports too: retain actual assumption warnings,
# rather than only testing a hand-written Python representation of their shape.
if os.environ['ASSUMED_TIMING']=='1':
    validation=[]
    for arm in ('hold','sell'):
        provenance=json.loads(Path(f'scores.{arm}.csv.provenance.json').read_text())
        validation.append(dict(opening_trade=provenance['decision']['opening_trade'], provenance=provenance))
        shutil.copyfile(f'audit/tax.{arm}.json', batch/'audit'/f'tax.{arm}.json')
    (folder/'validation.jsonl').write_text(''.join(json.dumps(r)+'\n' for r in validation))
    completion=dict(execution_tax_files={'fixture':native_jobs.retain_execution_tax_files(root,validation,[(batch,[42])])})
    report=native_tax_evidence.inspect({'assumed_native':(root,binding,inputs,completion)})
    assert report['paths_checked']==2
    assert 'Native Canadian loss accounting has unresolved closed sales.' not in report['blockers']
    warning=report['tax_rule_assumptions_used']['ca_superficial_loss_basis_assumed_at_window_close']
    assert warning['paths']==2 and warning['occurrences']>=2
    assert warning['uncertainty_class']=='tax_rule'
"#])
            .output().unwrap();
        assert!(
            checked.status.success(),
            "{}",
            String::from_utf8_lossy(&checked.stderr)
        );
    });
}
