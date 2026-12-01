//! Reuse supplied costs only after native admission and equality of named
//! opening custody/account contracts. This is not a household-policy proof.
use super::*;
use crate::opening_trades::batch::PreparedBatch;
use serde_json::{Value, json};
use std::path::PathBuf;

#[derive(clap::Args)]
pub struct Args {
    #[arg(long)]
    source_plan: PathBuf,
    #[arg(long)]
    evidence: PathBuf,
    /// An explicit quote/holdings snapshot and candidate set; never synthesized.
    #[arg(long)]
    opening_trades: PathBuf,
    /// Repeat LIFE=PLAN for every selected scenario.
    #[arg(long, required = true)]
    target: Vec<String>,
    #[arg(long)]
    lifecycle_template: Option<PathBuf>,
    #[arg(long, default_value_t = 0)]
    descendant_depth: u32,
    #[arg(long)]
    housing_whole_house_rent: Option<String>,
}

fn hash(bytes: &[u8]) -> String {
    super::super::output::sha256_hex(bytes)
}

/// Exhaustive projection destructuring prevents a new opening financial field
/// from silently disappearing from the equality check. Runtime UUIDs are not
/// portable; saved names and source row coordinates are.
fn opening_facts(
    loaded: &plan_loader::LoadedPlan,
    source: &CustodySource,
    evidence: &[u8],
) -> Result<Value> {
    let names = source
        .names
        .as_ref()
        .context("missing named source custody")?;
    let accounts = events::project(&loaded.compiled.log, &portfolio::AccountProjection, None)?;
    let holdings = events::project(&loaded.compiled.log, &portfolio::HoldingsProjection, None)?;
    let lot_sources = events::project(
        &loaded.compiled.log,
        &portfolio::OpeningLotSourcesProjection,
        None,
    )?;
    ensure!(
        accounts.keys().eq(holdings.per_account.keys()),
        "opening holdings omit an account"
    );
    let mut named = BTreeMap::new();
    for (account_id, account) in accounts {
        let portfolio::Account {
            id,
            legal_owners,
            tax_attribution,
            account_type,
            brokerage,
            opened_at,
            closed_at,
            currency,
        } = account;
        ensure!(
            id == account_id && brokerage.is_none(),
            "unsupported opening brokerage identity"
        );
        let domain::tax_attribution::TaxAttribution::SoleOwner(owner) = tax_attribution else {
            anyhow::bail!("source preparation requires a resolved sole tax owner");
        };
        let owner = names.member(owner).map_err(anyhow::Error::msg)?;
        let member = loaded
            .expanded
            .members
            .iter()
            .find(|m| m.name == owner)
            .context("opening owner missing from household")?;
        let owners = legal_owners
            .into_iter()
            .map(|id| names.member(id).map(str::to_owned))
            .collect::<std::result::Result<std::collections::BTreeSet<_>, _>>()
            .map_err(anyhow::Error::msg)?;
        let portfolio::AccountHoldings { balance, lots } = &holdings.per_account[&id];
        let lots = lots
            .iter()
            .map(|lot| {
                let mut value = super::inventory::lot_facts(lot, lot_sources.get(&(id, lot.id)));
                value["row"] = json!(names.lot(id, lot.id).map_err(anyhow::Error::msg)?);
                Ok(value)
            })
            .collect::<Result<Vec<_>>>()?;
        named.insert(
            names.account(id).map_err(anyhow::Error::msg)?.to_owned(),
            json!({"legal_owners":owners,"tax_owner":owner,"account_type":account_type,
                "opened_at":opened_at,"closed_at":closed_at,"currency":currency,
                "owner_birth_year":member.birth_year,"owner_sex":format!("{:?}",member.sex),
                "balance":balance,"lots":lots}),
        );
    }
    let contracts: BTreeMap<_, _> =
        plan_loader::retirement::continuation_accounts(&loaded.expanded)?
            .into_iter()
            .map(|a| (a.name.clone(), a))
            .collect();
    let retirement_facts: BTreeMap<_, _> = loaded
        .expanded
        .accounts
        .iter()
        .flatten()
        .map(|a| (a.name.clone(), &a.retirement_facts))
        .collect();
    // The reserve declaration is preserved, but a plan-derived target is
    // continuation policy, not opening custody: selected lives can have
    // different future spending. Each target still passes native policy
    // admission; no balances, ownership or tax costs are excluded here.
    let mut custody = source.opening.clone();
    custody.cash_reserve = None;
    let evidence: Value = serde_json::from_slice(evidence)?;
    Ok(
        json!({"schema_version":1,"scope":"opening_custody_and_account_contracts",
        "as_of":loaded.expanded.evaluation_date,"accounts":named,"contracts":contracts,
        "retirement_facts":retirement_facts,
        "custody_sha256":custody.named_binding_sha256(names).map_err(anyhow::Error::msg)?,
        "cash_reserve_declaration":evidence.get("cash_reserve"),
        "minimum_cash_usd":source.minimum_cash_usd}),
    )
}

fn validate_candidates(
    loaded: &plan_loader::LoadedPlan,
    source: &CustodySource,
    request: &Request,
) -> Result<()> {
    PreparedBatch::new(
        request,
        &loaded.compiled.log,
        request.validate(loaded)?,
        Some(source),
    )?;
    Ok(())
}

fn derive(
    source_evidence: &[u8],
    expected_opening: &Value,
    loaded: plan_loader::LoadedPlan,
    base: &Path,
    request: &Request,
) -> Result<Value> {
    let inputs = crate::score_provenance::inputs_sha256(&loaded.expanded, base)?;
    let mut evidence: Value = serde_json::from_slice(source_evidence)?;
    evidence["household_inputs_sha256"] = json!(inputs);
    let bytes = serde_json::to_vec(&evidence)?;
    // The changed full-plan identity is accepted only inside this staged native
    // operation. Both all-account equality and ordinary admission must succeed
    // before any derived bytes leave the process.
    let (loaded, source, admission) = load_bytes(&bytes, base, loaded, request)?;
    ensure!(
        opening_facts(&loaded, &source, &bytes)? == *expected_opening,
        "target changes opening custody, valuation, ownership or account contracts"
    );
    validate_candidates(&loaded, &source, request)?;
    Ok(
        json!({"household_inputs_sha256":inputs,"sha256":hash(&bytes),
        "evidence_json":String::from_utf8(bytes)?,"admission":admission}),
    )
}

pub fn run(args: Args) -> Result<()> {
    let result = prepare(&args)?;
    println!("{}", serde_json::to_string(&result)?);
    Ok(())
}

fn prepare(args: &Args) -> Result<Value> {
    let source_plan = args.source_plan.canonicalize()?;
    let mut targets = BTreeMap::new();
    for target in &args.target {
        let (life, path) = target.split_once('=').context("target must be LIFE=PLAN")?;
        ensure!(
            !life.trim().is_empty() && !path.is_empty(),
            "empty target life/plan"
        );
        ensure!(
            targets
                .insert(life.to_owned(), PathBuf::from(path).canonicalize()?)
                .is_none(),
            "duplicate target life"
        );
    }
    ensure!(
        !targets.is_empty(),
        "source preparation needs selected scenarios"
    );
    let load = |path: &Path| {
        crate::score::load_conditional_source_with_options(
            path,
            args.lifecycle_template.as_deref(),
            args.descendant_depth,
            args.housing_whole_house_rent.as_deref(),
        )
    };
    let files: BTreeMap<_, _> = std::iter::once(&source_plan)
        .chain(targets.values())
        .map(|p| Ok((p.clone(), plan_loader::plan_fingerprint(p)?)))
        .collect::<Result<_>>()?;
    let dependencies = || -> Result<plan_loader::fingerprint::SourceFiles> {
        let mut combined = plan_loader::fingerprint::SourceFiles::default();
        let declared: super::Evidence = serde_json::from_slice(&std::fs::read(&args.evidence)?)?;
        for path in files.keys() {
            let plan = plan_loader::fingerprint::plan_source_files(path)?;
            combined.files.extend(plan.files);
            combined.missing.extend(plan.missing);
            combined.include(&crate::score::run::source_template_path(
                path.parent(),
                args.lifecycle_template.as_deref(),
            ))?;
            for source in super::fund_history::source_paths(
                &declared.fund_distributions,
                path.parent().unwrap(),
            ) {
                combined.include(&source)?;
            }
        }
        for path in [
            &args.evidence,
            &args.opening_trades,
            &std::env::current_exe()?,
        ] {
            combined.include(path)?;
        }
        Ok(combined)
    };
    let sources = dependencies()?;
    let evidence = std::fs::read(&args.evidence)?;
    let request_bytes = std::fs::read(&args.opening_trades)?;
    let request: Request = serde_json::from_slice(&request_bytes)?;
    let (loaded, source, admission) = load_bytes(
        &evidence,
        source_plan.parent().unwrap(),
        load(&source_plan)?,
        &request,
    )?;
    let source_inputs =
        crate::score_provenance::inputs_sha256(&loaded.expanded, source_plan.parent().unwrap())?;
    let source_fingerprint = files[&source_plan].clone();
    validate_candidates(&loaded, &source, &request)?;
    let opening = opening_facts(&loaded, &source, &evidence)?;
    let mut result = BTreeMap::new();
    for (life, path) in targets {
        let mut derived = derive(
            &evidence,
            &opening,
            load(&path)?,
            path.parent().unwrap(),
            &request,
        )
        .with_context(|| format!("preparing accounting for {life}"))?;
        derived["plan"] = json!(path);
        derived["plan_fingerprint"] = json!(files[&path]);
        result.insert(life, derived);
    }
    for (path, fingerprint) in &files {
        ensure!(
            plan_loader::plan_fingerprint(path)? == *fingerprint,
            "plan changed during source preparation"
        );
    }
    ensure!(
        std::fs::read(&args.evidence)? == evidence
            && std::fs::read(&args.opening_trades)? == request_bytes,
        "accounting inputs changed during source preparation"
    );
    ensure!(
        sources == dependencies()?,
        "source dependencies changed during preparation"
    );
    Ok(
        json!({"schema_version":1,"kind":"selected_life_accounting_preparation",
        "engine_sha256":crate::score_provenance::hash_file(&std::env::current_exe()?)?,
        "source_plan":source_plan,"source_plan_fingerprint":source_fingerprint,
        "source_files":sources.files,"missing_source_files":sources.missing,
        "source_inputs_sha256":source_inputs,"source_admission":admission,
        "opening_request_sha256":hash(&request_bytes),"opening_facts_sha256":hash(&serde_json::to_vec(&opening)?),
        "scope":"opening_custody_and_account_contracts","targets":result,
        "worlds_generated":0,"independently_verified":false,
        "recommendation_eligible":false,"execution_authority":false}),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fixture(check: impl FnOnce(Args, Value)) {
        crate::opening_trades::tests::with_native_source_fixture(
            |original, request, source, path| {
                let base = path.parent().unwrap();
                let mut evidence = super::super::tests::evidence(&original, &source, base);
                // Include a non-taxable holding: equality of taxable books alone
                // cannot establish unchanged retirement assets or account access.
                let text = std::fs::read_to_string(&path).unwrap();
                let text = text.replacen(
                    "income: []",
                    "  - {name: roth, owner: alice, type: roth_ira, balance: 5000}\nincome: []",
                    1,
                );
                std::fs::write(&path, &text).unwrap();
                let loaded =
                    plan_loader::load_for_scoring(&path, Some(base), None, 0, None).unwrap();
                evidence["household_inputs_sha256"] =
                    json!(crate::score_provenance::inputs_sha256(&loaded.expanded, base).unwrap());
                let evidence_path = base.join("accounting.json");
                std::fs::write(&evidence_path, serde_json::to_vec(&evidence).unwrap()).unwrap();
                let opening_trades = base.join("request.json");
                std::fs::write(&opening_trades, serde_json::to_vec(&request).unwrap()).unwrap();
                let target = base.join("selected.yaml");
                // Alter only a future cost; original evidence must not be accepted
                // directly against this plan's different complete input identity.
                std::fs::write(
                    &target,
                    text.replace("amount_per_yr: 1200", "amount_per_yr: 2400"),
                )
                .unwrap();
                check(
                    Args {
                        source_plan: path,
                        evidence: evidence_path,
                        opening_trades,
                        target: vec![format!("selected={}", target.display())],
                        lifecycle_template: None,
                        descendant_depth: 0,
                        housing_whole_house_rent: None,
                    },
                    evidence,
                );
            },
        );
    }

    #[test]
    fn selected_lives_derive_reserves_from_their_shared_plan_policy() {
        fixture(|args, mut evidence| {
            let target = PathBuf::from(args.target[0].split_once('=').unwrap().1);
            for plan in [&args.source_plan, &target] {
                let text = std::fs::read_to_string(plan).unwrap();
                std::fs::write(
                    plan,
                    format!("{text}\ncash_buffer: {{months: 12, currency: usd}}\n"),
                )
                .unwrap();
            }
            let base = args.source_plan.parent().unwrap();
            let load_plan = |plan: &Path| {
                plan_loader::load_for_scoring(plan, Some(base), None, 0, None).unwrap()
            };
            let original = load_plan(&args.source_plan);
            evidence["household_inputs_sha256"] =
                json!(crate::score_provenance::inputs_sha256(&original.expanded, base).unwrap());
            evidence["cash_reserve"] = json!({"broker_account":"broker","target_from_plan":true,"coverage":"eligible_household_cash"});
            std::fs::write(&args.evidence, serde_json::to_vec(&evidence).unwrap()).unwrap();
            let result = prepare(&args).unwrap();
            let request: Request =
                serde_json::from_slice(&std::fs::read(&args.opening_trades).unwrap()).unwrap();
            let derived = result["targets"]["selected"]["evidence_json"]
                .as_str()
                .unwrap();
            let (_, source, _) = load_bytes(
                &serde_json::to_vec(&evidence).unwrap(),
                base,
                original,
                &request,
            )
            .unwrap();
            let (loaded, selected, _) =
                load_bytes(derived.as_bytes(), base, load_plan(&target), &request).unwrap();
            let reserve = selected.opening.cash_reserve.unwrap();
            assert_eq!(
                reserve.coverage,
                sim::portfolio_state::CashReserveCoverage::EligibleHouseholdCash
            );
            assert_eq!(
                reserve.target_real_usd,
                12. * read_model::cash_runway::monthly_burn_usd(
                    &loaded.expanded,
                    &loaded.compiled.log
                )
            );
            assert_ne!(
                reserve.target_real_usd,
                source.opening.cash_reserve.unwrap().target_real_usd
            );
            assert_eq!(
                serde_json::from_str::<Value>(derived).unwrap()["cash_reserve"],
                evidence["cash_reserve"]
            );
            evidence["cash_reserve"]["target_real_usd"] = json!(2000.);
            assert!(
                load_bytes(
                    &serde_json::to_vec(&evidence).unwrap(),
                    base,
                    load_plan(&args.source_plan),
                    &request
                )
                .is_err()
            );
        });
    }

    #[test]
    fn selected_lives_keep_original_acquisition_evidence_and_coverage_identity() {
        fixture(|args, mut original| {
            let base = args.source_plan.parent().unwrap();
            let loaded =
                plan_loader::load_for_scoring(&args.source_plan, Some(base), None, 0, None)
                    .unwrap();
            original["acquisition_history"] =
                json!({"broker":super::super::tests::acquisition_report(&loaded,"broker")});
            original["canadian_policy"] =
                super::super::canadian::tests::declaration(&loaded, &original);
            std::fs::write(&args.evidence, serde_json::to_vec(&original).unwrap()).unwrap();
            let result = prepare(&args).unwrap();
            let target = &result["targets"]["selected"];
            let derived: Value =
                serde_json::from_str(target["evidence_json"].as_str().unwrap()).unwrap();
            assert_eq!(
                derived["acquisition_history"],
                original["acquisition_history"]
            );
            assert_eq!(derived["canadian_policy"], original["canadian_policy"]);
            assert_eq!(
                target["admission"]["canadian_finalization"],
                result["source_admission"]["canadian_finalization"]
            );
            assert_eq!(
                target["admission"]["acquisition_history"],
                result["source_admission"]["acquisition_history"]
            );
            assert_eq!(
                target["admission"]["acquisition_history"]["replacement_capacity_seeded"],
                false
            );
            original["acquisition_history"]["broker"]["coverage"]["through_date"] =
                "2026-10-03".into();
            std::fs::write(&args.evidence, serde_json::to_vec(&original).unwrap()).unwrap();
            let changed = prepare(&args).unwrap();
            assert_ne!(
                changed["source_admission"]["sha256"],
                result["source_admission"]["sha256"]
            );
            assert_ne!(changed["targets"]["selected"]["sha256"], target["sha256"]);
            assert_ne!(
                changed["source_admission"]["canadian_finalization"]["sha256"],
                result["source_admission"]["canadian_finalization"]["sha256"]
            );
            assert_eq!(
                changed["targets"]["selected"]["admission"]["acquisition_history"]["accounts"]["broker"]
                    ["unobserved_days_after_report"],
                2
            );
            original["canadian_policy"]["scopes"][0]["affiliated_taxable_accounts"] =
                json!(["broker", "other", "roth"]);
            std::fs::write(&args.evidence, serde_json::to_vec(&original).unwrap()).unwrap();
            assert!(
                prepare(&args).is_err(),
                "an excluded wrapper needs its own evidence producer"
            );
        });
    }

    #[test]
    fn scenarios_reuse_exact_costs_only_after_native_equality_and_admission() {
        fixture(|args, original| {
            let result = prepare(&args).unwrap();
            let selected = &result["targets"]["selected"];
            let bytes = selected["evidence_json"].as_str().unwrap().as_bytes();
            let mut derived: Value = serde_json::from_slice(bytes).unwrap();
            assert_ne!(
                derived["household_inputs_sha256"],
                original["household_inputs_sha256"]
            );
            assert_eq!(selected["sha256"], hash(bytes));
            assert_eq!(
                result["source_admission"]["sha256"],
                hash(&std::fs::read(&args.evidence).unwrap())
            );
            assert_eq!(result["worlds_generated"], 0);
            assert_eq!(result["recommendation_eligible"], false);
            let dependencies: BTreeMap<_, _> = result["source_files"]
                .as_object()
                .unwrap()
                .iter()
                .map(|(path, digest)| (Path::new(path).canonicalize().unwrap(), digest))
                .collect();
            for path in [&args.source_plan, &args.evidence, &args.opening_trades] {
                let canonical = path.canonicalize().unwrap();
                assert_eq!(
                    dependencies[&canonical],
                    &json!(hash(&std::fs::read(path).unwrap()))
                );
            }
            assert!(dependencies.contains_key(Path::new(selected["plan"].as_str().unwrap())));
            assert!(result["missing_source_files"].is_array());
            derived["household_inputs_sha256"] = original["household_inputs_sha256"].clone();
            assert_eq!(
                derived, original,
                "cost/property/provenance values must be unchanged"
            );
            // A new compilation's random UUIDs cannot change the binding.
            assert_eq!(prepare(&args).unwrap(), result);
        });
    }

    #[test]
    fn preparation_tracks_external_fund_bytes_for_remote_staging_and_invalidation() {
        fixture(|args, mut evidence| {
            let path = args.source_plan.parent().unwrap().join("fund.json");
            let rows: Vec<_> = (0..=35).map(|day| {
                let date = chrono::NaiveDate::from_ymd_opt(2026, 8, 31).unwrap() + chrono::Duration::days(day);
                json!({"date":date,"close":100.,"distribution":0.,"capital_gain_distribution":0.})
            }).collect();
            let bytes = serde_json::to_vec(&rows).unwrap();
            std::fs::write(&path, &bytes).unwrap();
            evidence["fund_distributions"] = json!([{"account":"broker","symbol":"ABC",
                "source_path":path,"source_sha256":hash(&bytes),
                "contract":"ordinary_unhedged_us_ric_cash_constant_shares",
                "observed_from":"2026-09-01","observed_through":"2026-10-05"}]);
            std::fs::write(&args.evidence, serde_json::to_vec(&evidence).unwrap()).unwrap();
            let receipt = prepare(&args).unwrap();
            let canonical = path.canonicalize().unwrap();
            let recorded = receipt["source_files"]
                .as_object()
                .unwrap()
                .iter()
                .find(|(name, _)| Path::new(name).canonicalize().unwrap() == canonical)
                .unwrap()
                .1;
            assert_eq!(recorded, &json!(hash(&bytes)));
            let mut changed = bytes;
            changed.push(b' ');
            std::fs::write(&path, changed).unwrap();
            assert!(
                prepare(&args)
                    .unwrap_err()
                    .to_string()
                    .contains("source bytes differ")
            );
        });
    }

    #[test]
    fn current_holdings_prepare_without_any_proposed_basket() {
        fixture(|args, _| {
            let mut request: Value =
                serde_json::from_slice(&std::fs::read(&args.opening_trades).unwrap()).unwrap();
            request["candidates"] = json!([]);
            std::fs::write(&args.opening_trades, serde_json::to_vec(&request).unwrap()).unwrap();
            let result = prepare(&args).unwrap();
            assert_eq!(result["worlds_generated"], 0);
            assert_eq!(result["execution_authority"], false);
            assert_eq!(result["targets"].as_object().unwrap().len(), 1);
        });
    }

    #[test]
    fn changed_retirement_balance_allocation_wrapper_or_owner_are_rejected() {
        fixture(|args, _| {
            let path = PathBuf::from(args.target[0].split_once('=').unwrap().1);
            let original = std::fs::read_to_string(&path).unwrap();
            for changed in [
                original.replace("balance: 5000", "balance: 6000"),
                original.replace("balance: 5000", "balance: 5000, equity_fraction: 0.2"),
                original.replace("type: roth_ira", "type: traditional_ira"),
                original.replace("birth_year: 1940", "birth_year: 1941"),
                original.replace("balance: 5000", "balance: 5000, retirement_facts: {confirmed_on: 2026-10-05, provenance: household_attestation, account_type_confirmed: false}"),
                original.replace("balance: 5000", "balance: 5000, retirement_facts: {confirmed_on: 2026-10-05, provenance: household_attestation}"),
            ] {
                assert_ne!(changed, original);
                std::fs::write(&path, changed).unwrap();
                let error = prepare(&args).unwrap_err();
                assert!(format!("{error:#}").contains("target changes opening"), "{error:#}");
            }
        });
    }

    #[test]
    fn invalid_original_missing_duplicate_and_mixed_targets_produce_no_bundle() {
        fixture(|mut args, mut evidence| {
            let good = prepare(&args).unwrap();
            args.target.push(args.target[0].clone());
            assert!(
                prepare(&args)
                    .unwrap_err()
                    .to_string()
                    .contains("duplicate")
            );
            args.target.pop();
            let bad = args.source_plan.parent().unwrap().join("bad.yaml");
            let text = std::fs::read_to_string(&args.source_plan).unwrap();
            std::fs::write(&bad, text.replace("balance: 5000", "balance: 6000")).unwrap();
            args.target.push(format!("second={}", bad.display()));
            assert!(prepare(&args).is_err());
            args.target.pop();
            evidence["household_inputs_sha256"] = json!("0".repeat(64));
            std::fs::write(&args.evidence, serde_json::to_vec(&evidence).unwrap()).unwrap();
            assert!(
                prepare(&args)
                    .unwrap_err()
                    .to_string()
                    .contains("household source inputs")
            );
            assert_eq!(good["targets"].as_object().unwrap().len(), 1);
        });
    }
}
