//! Read-only execution of supplied opening baskets on the existing native books.
//! No futures, ranking, quote refresh, orders or second accounting implementation.
use super::{
    custody_source,
    opening_trades::{
        Request,
        batch::{CustodySource, PreparedArm, PreparedBatch},
    },
};
use anyhow::{Context, Result, ensure};
use chrono::Datelike;
use domain::id::AccountId;
use serde_json::{Value, json};
use std::{collections::BTreeSet, path::PathBuf};

#[derive(clap::Args)]
pub struct Args {
    #[arg(long)]
    plan: PathBuf,
    #[arg(long)]
    opening_trades: PathBuf,
    /// Required native custody/property/history and currency-cost evidence.
    #[arg(long)]
    opening_accounting: PathBuf,
    #[arg(long)]
    lifecycle_template: Option<PathBuf>,
    #[arg(long, default_value_t = 0)]
    descendant_depth: u32,
    #[arg(long)]
    housing_whole_house_rent: Option<String>,
}

fn audit(request: &Request, account: AccountId, arm: &PreparedArm) -> Result<Value> {
    let pair = arm
        .custody
        .as_ref()
        .context("pretrade requires native source custody")?;
    let state = sim::opening_sales::initial_state_for_pretrade(
        &arm.log,
        super::opening_trades::date(request.as_of),
        pair.executed().clone(),
    )?;
    let stats = state
        .proved_stats()
        .context("pretrade requires the proved books")?;
    let positions: Vec<_> = state
        .accounts()
        .map(|(id, held)| {
            json!({"account":id, "currency":held.currency,
            "lots":held.lots_iter().collect::<Vec<_>>()})
        })
        .collect();
    Ok(json!({
        "opening": request.audit(&arm.log, account)?,
        "positions_after_replacement_matching": positions,
        "proved_books": stats,
        "custody": pair.comparison_identity()?,
        "replacement_review": {
            "scope":"observed_opening_execution_only",
            "tax_coverage_status":"not_certified",
            "original_acquisition_review":arm.original_acquisition_review,
            "us_scope":state.us_replacement_status(),
            "canadian_status":state.canadian_finalization_status(),
            "canadian_blocker":state.canadian_finalization_blocker(),
            "canadian_property_blockers":state.canadian_property_blockers(),
            "losses_decided_as_of":state.losses_decided(request.as_of.year(), super::opening_trades::date(request.as_of)),
            "final_deductibility_certified":false,
        },
    }))
}

fn execute(
    request: &mut Request,
    loaded: &plan_loader::LoadedPlan,
    source: &CustodySource,
) -> Result<Vec<Value>> {
    let candidates = std::mem::take(&mut request.candidates);
    let mut ids = BTreeSet::from(["hold".to_owned()]);
    for candidate in &candidates {
        ensure!(
            !candidate.id.is_empty()
                && candidate
                    .id
                    .bytes()
                    .all(|c| c.is_ascii_alphanumeric() || c == b'_')
                && ids.insert(candidate.id.clone()),
            "duplicate, reserved or invalid candidate ID"
        );
    }
    let account = request.validate(loaded)?;
    let prepared = PreparedBatch::new(request, &loaded.compiled.log, account, Some(source))?;
    let mut receipts = vec![json!({"id":"hold", "status":"accepted",
        "audit":audit(request, account, prepared.arm("hold")?)?})];
    for candidate in candidates {
        let id = candidate.id.clone();
        request.candidates = vec![candidate];
        let result = (|| -> Result<Value> {
            ensure!(
                request.candidates[0].cash_topup_usd == 0.,
                "pretrade cannot fund a basket with a hypothetical cash top-up"
            );
            request.validate(loaded)?;
            let prepared =
                PreparedBatch::new(request, &loaded.compiled.log, account, Some(source))?;
            audit(request, account, prepared.arm(&id)?)
        })();
        receipts.push(match result {
            Ok(value) => json!({"id":id,"status":"accepted","candidate":request.candidates[0],"audit":value}),
            Err(error) => json!({"id":id,"status":"refused","candidate":request.candidates[0],"error":format!("{error:#}")}),
        });
    }
    Ok(receipts)
}

fn inspect(args: &Args) -> Result<Value> {
    let plan = args.plan.canonicalize()?;
    let base = plan.parent().context("plan needs a parent directory")?;
    let fingerprint = plan_loader::plan_fingerprint(&plan)?;
    let request_bytes =
        std::fs::read(&args.opening_trades).context("reading opening trade request")?;
    let evidence_bytes =
        std::fs::read(&args.opening_accounting).context("reading opening accounting evidence")?;
    let executable = std::env::current_exe()?;
    let engine = crate::score_provenance::hash_file(&executable)?;
    let dependencies = || -> Result<plan_loader::fingerprint::SourceFiles> {
        let mut files = plan_loader::fingerprint::plan_source_files(&plan)?;
        files.include(&super::source::source_template_path(
            Some(base),
            args.lifecycle_template.as_deref(),
        ))?;
        for path in custody_source::source_paths(&evidence_bytes, base)? {
            files.include(&path)?;
        }
        Ok(files)
    };
    let sources = dependencies()?;
    let mut request: Request = serde_json::from_slice(&request_bytes)?;
    // Admission validates source facts first. Each candidate is then validated
    // and executed separately so an unfunded arm cannot hide valid receipts.
    let candidates = std::mem::take(&mut request.candidates);
    let loaded = super::load_conditional_source_with_options(
        &plan,
        args.lifecycle_template.as_deref(),
        args.descendant_depth,
        args.housing_whole_house_rent.as_deref(),
    )?;
    let (loaded, source, admission) =
        custody_source::load(&args.opening_accounting, base, loaded, &request)?;
    request.candidates = candidates;
    let receipts = execute(&mut request, &loaded, &source)?;
    ensure!(
        dependencies()? == sources
            && plan_loader::plan_fingerprint(&plan)? == fingerprint
            && std::fs::read(&args.opening_trades)? == request_bytes
            && std::fs::read(&args.opening_accounting)? == evidence_bytes
            && crate::score_provenance::hash_file(&executable)? == engine,
        "pretrade source inputs or executable changed during the dry run"
    );
    let mut receipt = json!({
        "schema_version":1,"kind":"offline_pretrade","scope":"opening_execution_only",
        "execution_authority":false,"recommendation_eligible":false,"worlds_generated":0,
        "plan_fingerprint":fingerprint,"binary_sha256":engine,
        "request_sha256":super::output::sha256_hex(&request_bytes),
        "opening_accounting_sha256":super::output::sha256_hex(&evidence_bytes),
        "source_admission":admission,"source_files":sources,
        "all_execution_feasible":receipts.iter().all(|r| r["status"] == "accepted"),
        "tax_coverage_status":"not_certified",
        "candidates":receipts,
        "limitations":[
            "Gains are native execution receipts before unresolved replacement-loss adjustments; no annual tax is assessed.",
            "Known matches and basis changes are reported; open 30-day windows and absent household acquisition coverage cannot certify loss deductibility.",
        ],
    });
    receipt["receipt_sha256"] = json!(super::output::sha256_hex(&serde_json::to_vec(&receipt)?));
    Ok(receipt)
}

pub fn run(args: Args) -> Result<()> {
    let receipt = inspect(&args)?;
    println!("{}", serde_json::to_string(&receipt)?);
    ensure!(
        receipt["all_execution_feasible"] == true,
        "one or more pretrade baskets were refused; see JSON receipts"
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::opening_trades::{Candidate, Sale, tests::with_native_source_fixture};

    fn copy<T: serde::Serialize + serde::de::DeserializeOwned>(value: &T) -> T {
        serde_json::from_value(serde_json::to_value(value).unwrap()).unwrap()
    }

    #[test]
    fn candidate_receipts_refuse_overselling_overspending_and_cash_probes_without_mutation() {
        with_native_source_fixture(|loaded, mut request, source, _| {
            let before = source.opening.binding_sha256().unwrap();
            let events: Vec<_> = loaded.compiled.log.iter().map(|e| e.id).collect();
            let original: Candidate = copy(&request.candidates[0]);
            let mut over: Candidate = copy(&original);
            over.id = "oversell".into();
            over.sales[0].fraction = 1.01;
            let mut duplicate: Candidate = copy(&original);
            duplicate.id = "duplicate".into();
            duplicate.sales.push(Sale {
                lot: 0,
                fraction: 0.1,
            });
            let mut unfunded: Candidate = copy(&original);
            unfunded.id = "overspend".into();
            unfunded.buys[0].value_usd = 100_000.;
            let mut probe: Candidate = copy(&original);
            probe.id = "cash_probe".into();
            probe.cash_topup_usd = 1.;
            request.candidates = vec![over, duplicate, unfunded, probe, original];
            let receipts = execute(&mut request, &loaded, &source).unwrap();
            assert_eq!(receipts[0]["status"], "accepted");
            assert_eq!(receipts[1]["status"], "refused");
            assert!(
                receipts[1]["error"]
                    .as_str()
                    .unwrap()
                    .contains("invalid or duplicate lot sale")
            );
            assert_eq!(receipts[2]["status"], "refused");
            assert_eq!(receipts[3]["status"], "refused");
            assert!(receipts[3]["error"].as_str().unwrap().contains("overspend"));
            assert_eq!(receipts[4]["status"], "refused");
            assert!(
                receipts[4]["error"]
                    .as_str()
                    .unwrap()
                    .contains("hypothetical cash top-up")
            );
            assert_eq!(receipts[5]["status"], "accepted");
            assert_eq!(receipts[5]["audit"]["opening"]["cash_balance_usd"], "2000");
            assert_eq!(source.opening.binding_sha256().unwrap(), before);
            assert_eq!(
                loaded.compiled.log.iter().map(|e| e.id).collect::<Vec<_>>(),
                events
            );
        });
    }

    #[test]
    fn full_command_binds_inputs_reports_native_gain_and_replacement_effects_without_writes() {
        with_native_source_fixture(|loaded, request, source, plan| {
            let base = plan.parent().unwrap();
            let evidence = super::super::custody_source::tests::evidence(&loaded, &source, base);
            let trades = base.join("trades.json");
            let accounting = base.join("accounting.json");
            std::fs::write(&trades, serde_json::to_vec(&request).unwrap()).unwrap();
            std::fs::write(&accounting, serde_json::to_vec(&evidence).unwrap()).unwrap();
            let before = plan_loader::fingerprint::plan_source_files(&plan).unwrap();
            let args = Args {
                plan: plan.clone(),
                opening_trades: trades.clone(),
                opening_accounting: accounting.clone(),
                lifecycle_template: None,
                descendant_depth: 0,
                housing_whole_house_rent: None,
            };
            let receipt = inspect(&args).unwrap();
            assert_eq!(receipt["all_execution_feasible"], true);
            assert_eq!(receipt["worlds_generated"], 0);
            assert_eq!(receipt["execution_authority"], false);
            assert_eq!(receipt["tax_coverage_status"], "not_certified");
            assert_eq!(
                receipt["request_sha256"],
                crate::score_provenance::hash_file(&trades).unwrap()
            );
            assert_eq!(
                receipt["opening_accounting_sha256"],
                crate::score_provenance::hash_file(&accounting).unwrap()
            );
            let audit = &receipt["candidates"][1]["audit"];
            assert_eq!(audit["opening"]["cash_balance_usd"], "2000");
            let gains = audit["opening"]["realized_income"].as_array().unwrap();
            assert!(
                gains
                    .iter()
                    .any(|g| g["tax_facet"] == "RealizedLTCGUS" && g["amount"] == -3005.)
            );
            // The loss is $3,005 on 50 sold shares. The 49.9 new shares
            // replace 499/500 of it: $2,998.99 is deferred on the books.
            assert_eq!(audit["proved_books"]["matched_cents"][0], 299899);
            assert_eq!(audit["proved_books"]["matched_cents"][1], 0);
            assert_eq!(
                audit["replacement_review"]["final_deductibility_certified"],
                false
            );
            assert_eq!(audit["replacement_review"]["losses_decided_as_of"], false);
            assert_eq!(
                audit["replacement_review"]["original_acquisition_review"]["household_history_complete"],
                false
            );
            assert_eq!(
                plan_loader::fingerprint::plan_source_files(&plan).unwrap(),
                before
            );
            assert_eq!(
                std::fs::read(&trades).unwrap(),
                serde_json::to_vec(&request).unwrap()
            );
            assert_eq!(
                std::fs::read(&accounting).unwrap(),
                serde_json::to_vec(&evidence).unwrap()
            );
            // No approximate no-source path when evidence is unavailable.
            std::fs::remove_file(&accounting).unwrap();
            assert!(inspect(&args).is_err());
        });
    }
}
