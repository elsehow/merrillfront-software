//! Reduce actual counterfactual spending runs to a small One Tool artifact.
//! Missing evidence, household limits and held-out validation are first-class
//! states. The reducer never scores or changes the production policy.

use anyhow::{Context, Result, ensure};
use clap::Args;
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

#[derive(Args)]
pub struct CapacityArgs {
    /// Frozen study manifest. All referenced paths are relative to this file.
    pub manifest: PathBuf,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    schema_version: u32,
    as_of: String,
    source_plan_sha256: String,
    source_revision: String,
    source_plan: PathBuf,
    files: BTreeMap<PathBuf, String>,
    spending_start_year: i32,
    spending_end_year: i32,
    spending_description: String,
    commitment_description: String,
    preferences_confirmed: bool,
    /// Household preference; no default probability is invented by the engine.
    max_cut_probability: Option<f64>,
    /// Numerical measurement cutoff, not an acceptable household loss.
    cut_dust_usd: f64,
    lives: Vec<Life>,
    assumptions: Vec<String>,
    stock_percentages: Vec<u32>,
    extra_monthly_cad: Vec<u32>,
    search_seeds: Vec<u64>,
    validation_seeds: Vec<u64>,
    cases: Vec<Case>,
    #[serde(default)]
    selection_sets: Option<Vec<Vec<String>>>,
}

pub(super) const MAX_SELECTION_SETS: usize = 1024;

#[derive(Deserialize, serde::Serialize)]
#[serde(deny_unknown_fields)]
struct Life {
    id: String,
    title: String,
    #[serde(default)]
    note: String,
    salary_end_year: i32,
    home: String,
    housing_description: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    group_id: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    family: Option<Family>,
    #[serde(default)]
    input_limitations: Vec<String>,
    // Staging carries these display annotations for the planning coordinator.
    // The capacity reducer does not use or emit them.
    #[serde(default, rename = "housing_outcomes", skip_serializing)]
    _housing_outcomes: Option<String>,
    #[serde(default, rename = "shared_gift_year", skip_serializing)]
    _shared_gift_year: Option<i32>,
    #[serde(default, rename = "family_spending_assumptions", skip_serializing)]
    _family_spending_assumptions: Vec<String>,
    #[serde(default, rename = "recurring_line_names", skip_serializing)]
    _recurring_line_names: Vec<String>,
}

#[derive(Deserialize, serde::Serialize)]
#[serde(deny_unknown_fields)]
struct Family {
    child_count: u32,
    birth_years: Vec<i32>,
    children_per_bedroom: u32,
    floor_bedrooms: u32,
    home_bedrooms: u32,
    move_year: i32,
    empty_nest_year: i32,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    leave_age: Option<i32>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Case {
    life: String,
    assumption: String,
    stock_percent: u32,
    extra_monthly_cad: u32,
    phase: String,
    plan: PathBuf,
    directory: PathBuf,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Verdict {
    Supported,
    Breach,
    Unresolved,
}

fn verdict(probability: &Value, limit: Option<f64>) -> Verdict {
    let Some(limit) = limit else {
        return Verdict::Unresolved;
    };
    if probability["wilson_95_high"]
        .as_f64()
        .is_some_and(|p| p <= limit)
    {
        Verdict::Supported
    } else if probability["wilson_95_low"]
        .as_f64()
        .is_some_and(|p| p > limit)
    {
        Verdict::Breach
    } else {
        Verdict::Unresolved
    }
}

fn unique<T: Ord>(xs: &[T]) -> bool {
    xs.iter().collect::<BTreeSet<_>>().len() == xs.len()
}

fn validate(m: &Manifest) -> Result<()> {
    ensure!(
        [1, 2].contains(&m.schema_version),
        "unsupported capacity manifest"
    );
    ensure!(
        !m.lives.is_empty() && m.lives.len() <= 32,
        "one to thirty-two resolved lives required"
    );
    if let Some(sets) = &m.selection_sets {
        ensure!(
            !sets.is_empty() && sets.len() <= MAX_SELECTION_SETS,
            "invalid selection sets"
        );
        let mut seen = BTreeSet::new();
        for set in sets {
            ensure!(
                !set.is_empty() && unique(set),
                "empty or duplicate selection member"
            );
            ensure!(
                set.iter().all(|id| m.lives.iter().any(|l| &l.id == id)),
                "unknown selection member"
            );
            ensure!(
                seen.insert(set.iter().collect::<BTreeSet<_>>()),
                "duplicate selection set"
            );
        }
    } else {
        ensure!(
            m.schema_version == 1 && m.lives.len() <= 8,
            "explicit selection sets required"
        );
    }
    ensure!(
        unique(&m.lives.iter().map(|l| &l.id).collect::<Vec<_>>()),
        "duplicate life id"
    );
    ensure!(m.lives.iter().all(|l| !l.id.is_empty()), "empty life id");
    ensure!(
        !m.assumptions.is_empty() && unique(&m.assumptions),
        "assumptions must be explicit and unique"
    );
    ensure!(
        !m.stock_percentages.is_empty()
            && unique(&m.stock_percentages)
            && m.stock_percentages.iter().all(|&v| v <= 100),
        "invalid allocation grid"
    );
    ensure!(
        m.extra_monthly_cad.first() == Some(&0)
            && m.extra_monthly_cad.windows(2).all(|w| w[0] < w[1]),
        "spending grid must start at zero and increase"
    );
    ensure!(
        m.search_seeds.len() >= 2 && unique(&m.search_seeds),
        "distinct search futures required"
    );
    ensure!(
        m.validation_seeds.len() >= 2 && unique(&m.validation_seeds),
        "distinct validation futures required"
    );
    let search: BTreeSet<_> = m.search_seeds.iter().collect();
    ensure!(
        m.validation_seeds.iter().all(|s| !search.contains(s)),
        "validation futures overlap search"
    );
    ensure!(
        m.max_cut_probability
            .is_none_or(|p| p.is_finite() && (0.0..=1.0).contains(&p)),
        "invalid household probability limit"
    );
    ensure!(
        m.cut_dust_usd.is_finite() && m.cut_dust_usd >= 0.0,
        "invalid numerical dust cutoff"
    );
    ensure!(
        !m.spending_description.is_empty() && !m.commitment_description.is_empty(),
        "spending and commitments must be defined"
    );
    ensure!(
        m.spending_start_year <= m.spending_end_year,
        "invalid spending window"
    );
    ensure!(
        !m.preferences_confirmed || m.max_cut_probability.is_some(),
        "confirmed preferences require a probability limit"
    );
    for life in &m.lives {
        if m.schema_version == 2 {
            ensure!(
                life.group_id.as_ref().is_some_and(|g| !g.is_empty()),
                "life group missing"
            );
            let f = life.family.as_ref().context("family contract missing")?;
            ensure!(
                f.child_count > 0 && f.child_count as usize == f.birth_years.len(),
                "child count differs from birth cohort"
            );
            ensure!(
                [1, 2].contains(&f.children_per_bedroom),
                "invalid bedroom sharing contract"
            );
            ensure!(
                f.floor_bedrooms == 1 + f.child_count.div_ceil(f.children_per_bedroom)
                    && f.home_bedrooms >= f.floor_bedrooms,
                "housing is too small for the family contract"
            );
            // Archived manifests predate the explicit life model and required age 23.
            let leave_age = f.leave_age.unwrap_or(23);
            let youngest = f.birth_years.iter().max().context("missing birth cohort")?;
            ensure!(
                leave_age > 0
                    && youngest.checked_add(leave_age) == Some(f.empty_nest_year)
                    && f.move_year < f.empty_nest_year,
                "housing timing differs from child cohort"
            );
        }
    }
    Ok(())
}

/// Verify the declared capacity contract and each frozen trial before any job starts.
pub(super) fn validate_execution(root: &Path, manifest: &Value) -> Result<()> {
    let manifest: Manifest = serde_json::from_value(manifest.clone())?;
    validate(&manifest)?;
    for case in &manifest.cases {
        let expected = match case.phase.as_str() {
            "search" => &manifest.search_seeds,
            "validation" => &manifest.validation_seeds,
            _ => anyhow::bail!("unsupported capacity study phase"),
        };
        let trial_path = case.directory.join("trial.json");
        ensure!(
            manifest.files.contains_key(&trial_path),
            "trial is not frozen"
        );
        let trial: Value = serde_json::from_slice(&std::fs::read(path(root, &trial_path)?)?)?;
        let actual: Vec<u64> = serde_json::from_value(trial["seeds"].clone())
            .context("frozen trial lacks its declared futures")?;
        ensure!(
            actual.len() == expected.len()
                && actual.iter().collect::<BTreeSet<_>>() == expected.iter().collect(),
            "trial futures differ from its declared {} roster",
            case.phase
        );
    }
    Ok(())
}

fn check_family_plan(life: &Life, yaml: &Value) -> Result<()> {
    let Some(f) = &life.family else {
        return Ok(());
    };
    let births = yaml["children"]["cohort"]
        .as_array()
        .context("case child cohort absent")?
        .iter()
        .map(|c| c["birth_year"].as_i64())
        .collect::<Vec<_>>();
    ensure!(
        births
            == f.birth_years
                .iter()
                .map(|&y| Some(i64::from(y)))
                .collect::<Vec<_>>(),
        "family label differs from simulated children"
    );
    let phases = yaml["housing_needs"]
        .as_array()
        .context("case housing absent")?;
    let family = phases
        .iter()
        .find(|p| p["phase"] == "family")
        .context("family housing absent")?;
    let empty = phases
        .iter()
        .find(|p| p["phase"] == "empty_nest")
        .context("empty-nest housing absent")?;
    ensure!(
        family["spec"]["beds"] == f.floor_bedrooms
            && family["start_year"] == f.move_year
            && family["end_year"] == f.empty_nest_year - 1
            && empty["start_year"] == f.empty_nest_year,
        "family label differs from simulated housing"
    );
    if life.home == "rent" {
        ensure!(
            family["rent_only"] == true && f.home_bedrooms == f.floor_bedrooms,
            "rent life differs from housing plan"
        );
    } else {
        ensure!(
            family["flex_tiers"][0]["buy_spec"]["beds"] == f.home_bedrooms,
            "purchase bedrooms differ from family label"
        );
    }
    Ok(())
}

type Key = (String, String, u32, u32, String);

struct Checked {
    diagnostics: Value,
    verdict: Verdict,
    receipt_sha256: String,
}

fn path(root: &Path, relative: &Path) -> Result<PathBuf> {
    ensure!(
        !relative.is_absolute()
            && !relative
                .components()
                .any(|c| matches!(c, std::path::Component::ParentDir)),
        "study references must stay inside its frozen directory"
    );
    Ok(root.join(relative))
}

fn read_cases(m: &Manifest, root: &Path) -> Result<BTreeMap<Key, Checked>> {
    for (file, hash) in &m.files {
        ensure!(
            crate::score_provenance::hash_file(&path(root, file)?)? == *hash,
            "frozen study input changed: {}",
            file.display()
        );
    }
    ensure!(
        crate::score_provenance::hash_file(&path(root, &m.source_plan)?)? == m.source_plan_sha256,
        "source plan hash mismatch"
    );
    let mut cases = BTreeMap::new();
    let mut declared = BTreeSet::new();
    let mut compatibility: BTreeMap<String, Value> = BTreeMap::new();
    let mut engine = None;
    let mut binding = None;
    for c in &m.cases {
        ensure!(
            m.lives.iter().any(|l| l.id == c.life) && m.assumptions.contains(&c.assumption),
            "case has an undeclared life or assumption"
        );
        ensure!(
            m.stock_percentages.contains(&c.stock_percent)
                && m.extra_monthly_cad.contains(&c.extra_monthly_cad),
            "case outside declared search grid"
        );
        ensure!(
            ["search", "validation"].contains(&c.phase.as_str()),
            "unknown evidence phase"
        );
        let key = (
            c.life.clone(),
            c.assumption.clone(),
            c.stock_percent,
            c.extra_monthly_cad,
            c.phase.clone(),
        );
        ensure!(declared.insert(key.clone()), "duplicate capacity case");
        let directory = path(root, &c.directory)?;
        let scores = directory.join("scores.csv");
        let receipt_path = crate::score_provenance::sidecar(&scores);
        let plan = path(root, &c.plan)?;
        ensure!(
            m.files.contains_key(&c.plan),
            "case plan is not frozen in the study"
        );
        let yaml: Value = serde_yaml::from_slice(&std::fs::read(&plan)?)?;
        check_family_plan(m.lives.iter().find(|l| l.id == c.life).unwrap(), &yaml)?;
        // A missing receipt denotes an uncompleted job. Partial CSVs are not
        // admitted, and an existing invalid receipt still fails loudly.
        if !receipt_path.exists() {
            continue;
        }
        let extra = yaml["expenses"]["flexible"]
            .as_array()
            .context("case expenses missing")?
            .iter()
            .filter(|l| l["name"] == "one_tool_extra")
            .collect::<Vec<_>>();
        ensure!(
            extra.len() == 1,
            "case must declare one extra-spending stream"
        );
        let extra = extra[0];
        ensure!(
            extra["amount_per_yr"].as_f64() == Some(f64::from(c.extra_monthly_cad) * 12.0)
                && extra["currency"] == "cad"
                && extra["cadence"] == "monthly"
                && extra["real_growth_rate"].as_f64() == Some(0.0)
                && extra["start_year"] == m.spending_start_year
                && extra["end_year"] == m.spending_end_year,
            "extra-spending label differs from the actual simulated expense"
        );
        let receipt: Value = serde_json::from_slice(&std::fs::read(&receipt_path)?)?;
        ensure!(
            receipt["household"]["plan_sha256"] == crate::score_provenance::hash_file(&plan)?,
            "case plan differs from scored plan"
        );
        ensure!(
            receipt["decision"]["strategy"] == "fixed-plan-h",
            "capacity requires the current-information plan-spending policy"
        );
        let fraction = receipt["decision"]["params"]["stock_fraction"]
            .as_f64()
            .context("allocation absent in receipt")?;
        ensure!(
            (fraction * 100.0 - f64::from(c.stock_percent)).abs() < 1e-4,
            "case allocation differs from simulated policy"
        );
        let executable = receipt["engine"]["executable_sha256"]
            .as_str()
            .context("missing engine hash")?
            .to_owned();
        ensure!(
            engine.as_ref().is_none_or(|e| e == &executable),
            "capacity cases use different engines"
        );
        engine = Some(executable);
        ensure!(
            binding.as_ref().is_none_or(|b| b == &receipt["binding"]),
            "inconsistent execution rules across cases"
        );
        binding = Some(receipt["binding"].clone());
        let trial_path = c.directory.join("trial.json");
        ensure!(m.files.contains_key(&trial_path), "trial is not frozen");
        let trial: Value = serde_json::from_slice(&std::fs::read(path(root, &trial_path)?)?)?;
        ensure!(
            receipt["decision"]["params"] == trial["params"] && trial["strategy"] == "fixed-plan-h",
            "executed policy differs from frozen trial"
        );
        let worlds = &receipt["compatibility"]["worlds"];
        ensure!(!worlds.is_null(), "missing world provenance");
        if let Some(previous) = compatibility.get(&c.assumption) {
            ensure!(
                previous == worlds,
                "incompatible futures within an assumption"
            );
        } else {
            compatibility.insert(c.assumption.clone(), worlds.clone());
        }
        ensure!(
            receipt["compatibility"]["scoring"]["tax_mode"] == "tax-aware",
            "capacity must include tax-aware sequencing"
        );
        ensure!(
            receipt["binding"]["reserve_pre_fold_trades"] == true,
            "capacity requires post-purchase withdrawal sequencing"
        );
        ensure!(
            yaml["evaluation_date"] == m.as_of,
            "case date differs from study label"
        );
        ensure!(
            receipt["compatibility"]["worlds"]["calibration_override_sha256"]
                == m.files
                    .get(Path::new("calibration.toml"))
                    .context("missing frozen calibration")?
                    .as_str(),
            "calibration differs from study"
        );
        match c.assumption.as_str() {
            "reference" => ensure!(
                receipt["compatibility"]["worlds"]["equity_real_drift"].is_null(),
                "reference drift overridden"
            ),
            "equity_real_2pct" => ensure!(
                receipt["compatibility"]["worlds"]["equity_real_drift"]
                    .as_f64()
                    .is_some_and(|v| (v - 0.02).abs() < 1e-8),
                "low-return assumption differs from simulation"
            ),
            _ => anyhow::bail!("unsupported capacity model assumption"),
        }
        ensure!(
            m.files.contains_key(Path::new("lifecycle.yaml")),
            "lifecycle template is not frozen"
        );
        let template: plan_loader::DescendantTemplate =
            serde_yaml::from_slice(&std::fs::read(root.join("lifecycle.yaml"))?)?;
        let loaded = plan_loader::load_for_scoring(&plan, plan.parent(), Some(&template), 0, None)?;
        ensure!(
            receipt["household"]["inputs_sha256"]
                == crate::score_provenance::inputs_sha256(
                    &loaded.expanded,
                    plan.parent().unwrap()
                )?,
            "expanded household inputs differ from scored inputs; regenerate evidence"
        );
        crate::score_provenance::check(&[&scores])?;
        let (seeds, diagnostics) = crate::spending_review::capacity_paths(
            &scores,
            &directory.join("trace.csv"),
            m.cut_dust_usd,
        )?;
        let mut expected = if c.phase == "search" {
            m.search_seeds.clone()
        } else {
            m.validation_seeds.clone()
        };
        expected.sort_unstable();
        ensure!(
            seeds == expected,
            "case does not contain its complete declared future cohort"
        );
        cases.insert(
            key,
            Checked {
                verdict: verdict(
                    &diagnostics["any_commitment_missed"],
                    m.max_cut_probability.filter(|_| m.preferences_confirmed),
                ),
                diagnostics,
                receipt_sha256: crate::score_provenance::hash_file(&receipt_path)?,
            },
        );
    }
    Ok(cases)
}

fn check_confirmation(
    m: &Manifest,
    cases: &BTreeMap<Key, Checked>,
    root: &Path,
    manifest_hash: &str,
) -> Result<()> {
    if !cases.keys().any(|k| k.4 == "validation") {
        return Ok(());
    }
    let freeze: Value = serde_json::from_slice(
        &std::fs::read(root.join("confirmation.json"))
            .context("validation requires a frozen search receipt")?,
    )?;
    ensure!(
        freeze["manifest_sha256"] == manifest_hash,
        "confirmation belongs to another study"
    );
    for c in m.cases.iter().filter(|c| c.phase == "search") {
        let key = (
            c.life.clone(),
            c.assumption.clone(),
            c.stock_percent,
            c.extra_monthly_cad,
            c.phase.clone(),
        );
        let checked = cases
            .get(&key)
            .context("confirmation requires the full search grid")?;
        ensure!(
            freeze["search_receipts"][c.directory.to_str().context("non-UTF8 path")?]
                == checked.receipt_sha256,
            "search evidence changed after freezing confirmation"
        );
    }
    let pairs = freeze["pairs"]
        .as_array()
        .context("confirmation candidates absent")?;
    for key in cases.keys().filter(|k| k.4 == "validation") {
        ensure!(
            pairs.contains(&json!([key.2, key.3])),
            "validation case was not frozen"
        );
    }
    Ok(())
}

fn selection(m: &Manifest, selected: &[&Life], cases: &BTreeMap<Key, Checked>) -> Value {
    let mut candidates = Vec::new();
    for &stock in &m.stock_percentages {
        for &extra in &m.extra_monthly_cad {
            let mut covered = 0;
            let mut supported = true;
            let mut breached = false;
            let mut worst = 0.0_f64;
            let mut binding = None;
            for life in selected {
                for assumption in &m.assumptions {
                    let key = (
                        life.id.clone(),
                        assumption.clone(),
                        stock,
                        extra,
                        "search".into(),
                    );
                    let Some(case) = cases.get(&key) else {
                        supported = false;
                        continue;
                    };
                    covered += 1;
                    // Search screens candidates using the empirical frequency;
                    // only unused confirmation paths can support an output.
                    let estimate = case.diagnostics["any_commitment_missed"]["estimate"]
                        .as_f64()
                        .unwrap();
                    supported &= life.input_limitations.is_empty()
                        && m.preferences_confirmed
                        && m.max_cut_probability.is_some_and(|limit| estimate <= limit);
                    breached |= m.max_cut_probability.is_some_and(|limit| estimate > limit);
                    let upper = case.diagnostics["any_commitment_missed"]["wilson_95_high"]
                        .as_f64()
                        .unwrap();
                    if upper >= worst {
                        worst = upper;
                        binding = Some(json!({"life": life.id, "assumption": assumption}));
                    }
                }
            }
            let status = if breached {
                "screened_out"
            } else if supported {
                "candidate"
            } else {
                "unresolved"
            };
            candidates.push(json!({"stock_percent":stock,"extra_monthly_cad":extra,"status":status,"covered":covered,"expected":selected.len()*m.assumptions.len(),"cut_probability_upper":if covered>0 {Some(worst)} else {None},"binding":binding}));
        }
    }
    // This reducer reports the tested capacity, never an interpolated optimum.
    // At equal supported amounts, retain the incumbent (90%) when available,
    // otherwise choose less equity. No weights over lives or assumed models.
    let search_complete = candidates.iter().all(|c| c["covered"] == c["expected"]);
    let best = candidates
        .iter()
        .filter(|c| search_complete && c["status"] == "candidate")
        .max_by_key(|c| {
            let stock = c["stock_percent"].as_u64().unwrap();
            (
                c["extra_monthly_cad"].as_u64().unwrap(),
                stock == 90,
                100 - stock,
            )
        });
    let mut result = best.cloned();
    let mut status = "unresolved";
    if let Some(candidate) = result.as_mut() {
        let stock = candidate["stock_percent"].as_u64().unwrap() as u32;
        let extra = candidate["extra_monthly_cad"].as_u64().unwrap() as u32;
        let mut confirmed = true;
        let mut breach = false;
        let mut upper = 0.0_f64;
        let mut covered = 0;
        for life in selected {
            for assumption in &m.assumptions {
                let key = (
                    life.id.clone(),
                    assumption.clone(),
                    stock,
                    extra,
                    "validation".into(),
                );
                let Some(case) = cases.get(&key) else {
                    confirmed = false;
                    continue;
                };
                covered += 1;
                confirmed &= case.verdict == Verdict::Supported;
                breach |= case.verdict == Verdict::Breach;
                let p = case.diagnostics["any_commitment_missed"]["wilson_95_high"]
                    .as_f64()
                    .unwrap();
                if p >= upper {
                    upper = p;
                    candidate["binding"] = json!({"life":life.id,"assumption":assumption});
                }
            }
        }
        status = if confirmed {
            "supported"
        } else if breach {
            "failed_confirmation"
        } else {
            "unresolved"
        };
        candidate["status"] = json!(status);
        candidate["at_grid_ceiling"] = json!(Some(&extra) == m.extra_monthly_cad.last());
        candidate["covered"] = json!(covered);
        candidate["cut_probability_upper"] = if covered > 0 {
            json!(upper)
        } else {
            Value::Null
        };
    }
    // A failed confirmation never causes us to choose a different candidate
    // from those same validation draws. Refine using fresh confirmation seeds.
    json!({"life_ids":selected.iter().map(|l| &l.id).collect::<Vec<_>>(),"status":status,"search_complete":search_complete,"result":if status=="supported" {result.clone()} else {None},"search_candidate":result,"candidates":candidates})
}

pub fn run(args: CapacityArgs) -> Result<()> {
    let m: Manifest = serde_json::from_slice(&std::fs::read(&args.manifest)?)?;
    validate(&m)?;
    let root = args.manifest.parent().unwrap_or(Path::new("."));
    let cases = read_cases(&m, root)?;
    let manifest_hash = crate::score_provenance::hash_file(&args.manifest)?;
    check_confirmation(&m, &cases, root, &manifest_hash)?;
    let sets = m.selection_sets.clone().unwrap_or_else(|| {
        (1..1usize << m.lives.len())
            .map(|mask| {
                m.lives
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| mask & (1 << i) != 0)
                    .map(|(_, l)| l.id.clone())
                    .collect()
            })
            .collect()
    });
    let selections = sets
        .iter()
        .map(|ids| {
            let selected: Vec<_> = m.lives.iter().filter(|l| ids.contains(&l.id)).collect();
            selection(&m, &selected, &cases)
        })
        .collect::<Vec<_>>();
    let artifact = json!({
        "schema_version":m.schema_version,"kind":"one_tool_capacity","as_of":m.as_of,
        "source_plan_sha256":m.source_plan_sha256,"source_revision":m.source_revision,
        "study_sha256":manifest_hash,
        "spending_description":m.spending_description,"commitment_description":m.commitment_description,
        "preferences_confirmed":m.preferences_confirmed,
        "spending_start_year":m.spending_start_year,"spending_end_year":m.spending_end_year,
        "max_cut_probability":m.max_cut_probability,"cut_dust_usd":m.cut_dust_usd,
        "currency":"CAD","price_basis":"real, at the plan evaluation date",
        "lives":m.lives,"assumptions":m.assumptions,"selections":selections,
        "completed_cases":cases.len(),"declared_cases":m.cases.len(),
        "evidence":cases.iter().map(|(k,v)| json!({"life":k.0,"assumption":k.1,"stock_percent":k.2,"extra_monthly_cad":k.3,"phase":k.4,"receipt_sha256":v.receipt_sha256,"diagnostics":v.diagnostics})).collect::<Vec<_>>(),
        "interpretation":"Tested recurring spending under a fixed allocation, not a proven maximum. Pointwise 95% sampling intervals condition on each declared model; they are not a simultaneous guarantee. No probability is assigned to structural assumptions. Production policy is unchanged."
    });
    serde_json::to_writer_pretty(std::io::stdout().lock(), &artifact)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn family_labels_must_match_the_actual_children_and_housing() {
        let mut life: Life = serde_json::from_value(json!({
            "id":"timekids3","group_id":"time","title":"Time","note":"",
            "salary_end_year":2027,"home":"rent","housing_description":"4 bedrooms",
            "family":{"child_count":3,"birth_years":[2027,2028,2030],"children_per_bedroom":1,
                "floor_bedrooms":4,"home_bedrooms":4,"move_year":2029,"empty_nest_year":2053}
        }))
        .unwrap();
        let plan = json!({"children":{"cohort":[{"birth_year":2027},{"birth_year":2028},{"birth_year":2030}]},
            "housing_needs":[{"phase":"family","spec":{"beds":4},"start_year":2029,"end_year":2052,"rent_only":true},
            {"phase":"empty_nest","start_year":2053}]});
        check_family_plan(&life, &plan).unwrap();
        let mut wrong = plan.clone();
        wrong["children"]["cohort"].as_array_mut().unwrap().pop();
        assert!(
            check_family_plan(&life, &wrong)
                .unwrap_err()
                .to_string()
                .contains("children")
        );
        wrong = plan.clone();
        wrong["housing_needs"][1]["start_year"] = json!(2051);
        assert!(
            check_family_plan(&life, &wrong)
                .unwrap_err()
                .to_string()
                .contains("housing")
        );
        life.family.as_mut().unwrap().floor_bedrooms = 3;
        assert!(check_family_plan(&life, &plan).is_err());
    }

    #[test]
    fn unresolved_family_income_cannot_produce_a_recommendation() {
        let mut m = manifest();
        let cases = grid(&m);
        m.lives[1]
            .input_limitations
            .push("Additional parental leave unpriced".into());
        assert!(selection(&m, &m.lives.iter().collect::<Vec<_>>(), &cases)["result"].is_null());
        assert_eq!(selection(&m, &[&m.lives[0]], &cases)["status"], "supported");
    }
    #[test]
    fn changed_costs_invalidate_fingerprint() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let plan = root.join("crates/plan-loader/tests/fixtures/invented_integration.yaml");
        let template: plan_loader::DescendantTemplate = serde_yaml::from_slice(
            &std::fs::read(root.join("crates/plan-loader/tests/fixtures/lifecycle.synthetic.yaml"))
                .unwrap(),
        )
        .unwrap();
        let scored =
            plan_loader::load_for_scoring(&plan, plan.parent(), Some(&template), 0, None).unwrap();
        let a = crate::score_provenance::inputs_sha256(&scored.expanded, plan.parent().unwrap())
            .unwrap();
        // Changing a compiled expense changes affordability. The shared
        // fingerprint must change.
        let mut changed = scored.expanded.clone();
        changed.expenses.essential[0].amount_per_yr += 1.0;
        assert_ne!(
            a,
            crate::score_provenance::inputs_sha256(&changed, plan.parent().unwrap()).unwrap()
        );
    }
    fn manifest() -> Manifest {
        serde_json::from_value(json!({"schema_version":1,"as_of":"2026-09-04","source_plan_sha256":"hash","source_revision":"revision","source_plan":"source.yaml","files":{},
            "spending_start_year":2027,"spending_end_year":2103,"spending_description":"steady","commitment_description":"all","preferences_confirmed":true,"max_cut_probability":0.05,"cut_dust_usd":0.01,
            "lives":[{"id":"a","title":"A","note":"","salary_end_year":2027,"home":"rent","housing_description":"rent"},{"id":"b","title":"B","note":"","salary_end_year":2047,"home":"rent","housing_description":"rent"}],
            "assumptions":["reference","low"],"stock_percentages":[60,90],"extra_monthly_cad":[0,1000],"search_seeds":[1,2],"validation_seeds":[3,4],"cases":[]})).unwrap()
    }
    fn grid(m: &Manifest) -> BTreeMap<Key, Checked> {
        let mut grid = BTreeMap::new();
        for l in &m.lives {
            for a in &m.assumptions {
                for &s in &m.stock_percentages {
                    for &e in &m.extra_monthly_cad {
                        for p in ["search", "validation"] {
                            grid.insert((l.id.clone(), a.clone(), s,e,p.into()), Checked { verdict:Verdict::Supported, receipt_sha256:"hash".into(), diagnostics:json!({"any_commitment_missed":{"estimate":0.0,"wilson_95_high":0.01}}) });
                        }
                    }
                }
            }
        }
        grid
    }
    #[test]
    fn every_selected_life_and_assumption_must_be_covered() {
        let m = manifest();
        let mut cases = grid(&m);
        let lives = m.lives.iter().collect::<Vec<_>>();
        assert_eq!(selection(&m, &lives, &cases)["status"], "supported");
        cases.remove(&("b".into(), "low".into(), 90, 1000, "search".into()));
        assert!(selection(&m, &lives, &cases)["result"].is_null());
        assert_eq!(selection(&m, &[&m.lives[0]], &cases)["status"], "supported");
    }
    #[test]
    fn validation_failure_does_not_select_a_luckier_runner_up_or_claim_baseline_shortfall() {
        let m = manifest();
        let mut cases = grid(&m);
        let lives = m.lives.iter().collect::<Vec<_>>();
        cases
            .get_mut(&("b".into(), "low".into(), 90, 1000, "validation".into()))
            .unwrap()
            .verdict = Verdict::Breach;
        let result = selection(&m, &lives, &cases);
        assert_eq!(result["status"], "failed_confirmation");
        assert!(result["result"].is_null());
        assert_eq!(result["search_candidate"]["stock_percent"], 90);
    }
    #[test]
    fn no_preferences_is_pending_never_zero_spending_or_a_recommendation() {
        let mut m = manifest();
        let cases = grid(&m);
        m.preferences_confirmed = false;
        let result = selection(&m, &m.lives.iter().collect::<Vec<_>>(), &cases);
        assert!(result["result"].is_null());
        assert!(result["search_candidate"].is_null());
        m.max_cut_probability = None;
        assert!(selection(&m, &m.lives.iter().collect::<Vec<_>>(), &cases)["result"].is_null());
    }
    #[test]
    fn protected_life_can_limit_spending_and_grid_ceiling_is_explicit() {
        let m = manifest();
        let mut cases = grid(&m);
        assert_eq!(
            selection(&m, &[&m.lives[0]], &cases)["result"]["at_grid_ceiling"],
            true
        );
        for stock in [60, 90] {
            cases
                .get_mut(&("b".into(), "low".into(), stock, 1000, "search".into()))
                .unwrap()
                .diagnostics["any_commitment_missed"]["estimate"] = json!(0.5);
        }
        let result = selection(&m, &m.lives.iter().collect::<Vec<_>>(), &cases);
        assert_eq!(result["result"]["extra_monthly_cad"], 0);
        assert_eq!(result["result"]["at_grid_ceiling"], false);
    }
    #[test]
    fn reject_overlapping_futures() {
        let mut m = manifest();
        validate(&m).unwrap();
        m.validation_seeds = vec![2, 3];
        assert!(validate(&m).is_err());
    }
    #[test]
    fn no_household_limit_or_borderline_evidence_produces_no_verdict() {
        let p = json!({"wilson_95_low":0.001,"wilson_95_high":0.02});
        assert_eq!(verdict(&p, None), Verdict::Unresolved);
        assert_eq!(verdict(&p, Some(0.01)), Verdict::Unresolved);
        assert_eq!(verdict(&p, Some(0.03)), Verdict::Supported);
        assert_eq!(verdict(&p, Some(0.0001)), Verdict::Breach);
    }
}
