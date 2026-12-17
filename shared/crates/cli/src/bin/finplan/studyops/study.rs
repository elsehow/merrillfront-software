use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use serde_json::{Value, json};

use super::family::{Model, scale, stage_life};
use super::{array, hash, list, read_json, read_yaml, text, write_json, write_yaml};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Recipe {
    preferences_confirmed: bool,
    max_cut_probability: Value,
    gifts: String,
    spending_start_year: i32,
    spending_end_year: i32,
    child_counts: Vec<usize>,
    children_per_bedroom: usize,
    stock_percentages: Vec<u32>,
    extra_monthly_cad: Vec<u32>,
    search_seeds: Vec<u64>,
    validation_seeds: Vec<u64>,
    lives: Vec<Value>,
    gift_timing: Option<String>,
    family_spending: Option<String>,
    housing_move_year: Option<i32>,
    housing_outcomes: Option<String>,
}

impl Recipe {
    fn validate(&self, model: &Model) -> Result<()> {
        ensure!(
            matches!(
                self.gift_timing.as_deref(),
                None | Some("youngest_30_equal")
            ),
            "unsupported gift timing"
        );
        ensure!(
            matches!(self.family_spending.as_deref(), None | Some("age_scaled")),
            "unsupported family spending"
        );
        ensure!(
            self.housing_move_year
                .is_none_or(|year| year == model.housing_move_year),
            "preview housing move must match the explicit life model"
        );
        ensure!(
            matches!(
                self.housing_outcomes.as_deref(),
                None | Some("needs_then_quality" | "nice_then_office" | "saved_ladder")
            ),
            "unknown housing outcome ladder"
        );
        ensure!(
            matches!(self.gifts.as_str(), "base" | "full"),
            "gifts must select base or full source-template streams"
        );
        ensure!(
            matches!(self.children_per_bedroom, 1 | 2),
            "children_per_bedroom must be one or two"
        );
        Ok(())
    }
}

fn cohorts(source: &Value) -> Result<BTreeMap<usize, Vec<Value>>> {
    let base = array(&source["children"], "cohort")?;
    let alternates = source["uncertainty"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|axis| axis["target"] == json!({"children":"cohort"}))
        .map(|axis| array(axis, "alternatives"))
        .collect::<Result<Vec<_>>>()?;
    let mut cohorts = BTreeMap::from([(base.len(), base.clone())]);
    for alternate in alternates.into_iter().flatten() {
        let alternate = alternate
            .as_array()
            .context("alternative child cohort must be a list")?;
        cohorts.insert(alternate.len(), alternate.clone());
    }
    Ok(cohorts)
}

fn stage_gifts(dir: &Path, base: &mut Value, recipe: &Recipe) -> Result<Vec<Value>> {
    if recipe.gifts == "base" {
        let mut template = read_yaml(&bound_file(dir, text(&base["children"], "template")?)?)?;
        list(&mut template, "streams")?.retain(|stream| stream["name"] != "gift_stretch_premium");
        write_yaml(&dir.join("children-base-gifts.yaml"), &template)?;
        base["children"]["template"] = json!("children-base-gifts.yaml");
        list(base, "goals")?.retain(|goal| goal["id"] != "child_gift_stretch");
    }
    if recipe.gift_timing.is_none() {
        return Ok(Vec::new());
    }
    let mut template = read_yaml(&bound_file(dir, text(&base["children"], "template")?)?)?;
    let streams = list(&mut template, "streams")?;
    let is_gift = |stream: &Value| {
        matches!(
            stream["name"].as_str(),
            Some("gift_base_premium" | "gift_stretch_premium")
        )
    };
    let gifts = streams
        .iter()
        .filter(|stream| is_gift(stream))
        .cloned()
        .collect::<Vec<_>>();
    ensure!(
        !gifts.is_empty()
            && gifts.iter().all(|stream| stream["tier"] == "flexible"
                && stream["start_age"] == 30
                && stream["end_age"] == 30),
        "shared gift needs the source age-30 flexible gift streams"
    );
    streams.retain(|stream| !is_gift(stream));
    write_yaml(&dir.join("children-shared-gift.yaml"), &template)?;
    base["children"]["template"] = json!("children-shared-gift.yaml");
    Ok(gifts)
}

fn shared_gift(plan: &mut Value, life: &mut Value, count: usize, gifts: &[Value]) -> Result<()> {
    if gifts.is_empty() {
        return Ok(());
    }
    let newest = serde_json::from_value::<Vec<i32>>(life["family"]["birth_years"].clone())?
        .into_iter()
        .max()
        .context("missing youngest child")?;
    let gift_year = newest.checked_add(30).context("gift year overflow")?;
    life["shared_gift_year"] = json!(gift_year);
    let streams = list(&mut plan["expenses"], "flexible")?;
    for child in 1..=count {
        for gift in gifts {
            let item = gift.as_object().context("gift must be a mapping")?;
            let mut line = item.clone();
            for key in ["tier", "start_age", "end_age"] {
                line.remove(key);
            }
            line.insert(
                "name".into(),
                json!(format!("child{child}_{}", text(gift, "name")?)),
            );
            line.insert("start_year".into(), json!(gift_year));
            line.insert("end_year".into(), json!(gift_year));
            line.insert(
                "description".into(),
                json!("Equal share of one family gift when the youngest child turns 30."),
            );
            streams.push(Value::Object(line));
        }
    }
    Ok(())
}

pub(super) fn bound_file(dir: &Path, name: &str) -> Result<std::path::PathBuf> {
    let path = dir
        .join(name)
        .canonicalize()
        .with_context(|| format!("frozen input changed: {name}"))?;
    ensure!(path.starts_with(dir), "frozen input changed: {name}");
    Ok(path)
}

fn subsets<T: Copy>(values: &[T]) -> Vec<Vec<T>> {
    fn combinations<T: Copy>(
        values: &[T],
        count: usize,
        prefix: &mut Vec<T>,
        out: &mut Vec<Vec<T>>,
    ) {
        if count == 0 {
            out.push(prefix.clone());
            return;
        }
        for index in 0..=values.len() - count {
            prefix.push(values[index]);
            combinations(&values[index + 1..], count - 1, prefix, out);
            prefix.pop();
        }
    }
    let mut sets = Vec::new();
    for count in 1..=values.len() {
        combinations(values, count, &mut Vec::new(), &mut sets);
    }
    sets
}

fn hash_files(root: &Path, here: &Path, files: &mut BTreeMap<String, String>) -> Result<()> {
    for entry in fs::read_dir(here)? {
        let entry = entry?;
        let path = entry.path();
        if entry.file_type()?.is_dir() {
            hash_files(root, &path, files)?;
        } else if path.is_file() {
            let name = path
                .strip_prefix(root)?
                .to_str()
                .context("non-UTF-8 study input path")?;
            files.insert(name.to_owned(), hash(&bound_file(root, name)?)?);
        }
    }
    Ok(())
}

fn make_cases(
    out: &Path,
    life: &Value,
    plan: &Value,
    recipe: &Recipe,
    cases: &mut Vec<Value>,
) -> Result<()> {
    let id = text(life, "id")?;
    ensure!(
        !id.is_empty() && id.chars().all(char::is_alphanumeric),
        "life ids must be alphanumeric"
    );
    for extra in &recipe.extra_monthly_cad {
        let mut plan = plan.clone();
        list(&mut plan["expenses"], "flexible")?.push(json!({
            "name":"one_tool_extra", "label":"Extra everyday spending",
            "amount_per_yr":u64::from(*extra)*12, "currency":"cad", "cadence":"monthly",
            "real_growth_rate":0.0, "start_year":recipe.spending_start_year, "end_year":recipe.spending_end_year
        }));
        list(&mut plan, "goals")?.push(
            json!({"id":"one_tool_extra","priority":1000,"binds":[{"lines":["one_tool_extra"]}]}),
        );
        let name = format!("{id}-{extra}.yaml");
        write_yaml(&out.join(&name), &plan)?;
        let housing = if life["home"] == "rent" {
            json!({})
        } else {
            json!({"buy_rung":1})
        };
        for assumption in ["reference", "equity_real_2pct"] {
            for stock in &recipe.stock_percentages {
                for (phase, seeds) in [
                    ("search", &recipe.search_seeds),
                    ("validation", &recipe.validation_seeds),
                ] {
                    let directory = format!("{phase}/{id}-{assumption}-{stock}-{extra}");
                    let target = out.join(&directory);
                    fs::create_dir_all(&target)?;
                    write_json(
                        &target.join("trial.json"),
                        &json!({
                            "strategy":"fixed-plan-h","params":{"stock_fraction": f64::from(*stock)/100.0,"housing":housing},
                            "seeds": seeds, "tail_alpha":0.1
                        }),
                    )?;
                    cases.push(json!({
                        "life":id, "assumption":assumption, "stock_percent":stock,
                        "extra_monthly_cad":extra, "phase":phase, "plan":name, "directory":directory
                    }));
                }
            }
        }
    }
    Ok(())
}

pub fn stage(directory: &Path, model: &Path, source_revision: Option<String>) -> Result<Value> {
    let out = directory.canonicalize()?;
    ensure!(
        !out.join("manifest.json").exists(),
        "output must be empty; create a new study instead of replacing evidence"
    );
    let source = read_yaml(&out.join("source.yaml"))?;
    let recipe: Recipe =
        read_json(&out.join("recipe.json")).context("recipe keys must match the draft schema")?;
    let model: Model = read_json(model).context("Incomplete explicit life model")?;
    model.validate()?;
    recipe.validate(&model)?;
    let cohorts = cohorts(&source)?;
    ensure!(
        !recipe.child_counts.is_empty()
            && recipe
                .child_counts
                .iter()
                .copied()
                .collect::<BTreeSet<_>>()
                .len()
                == recipe.child_counts.len()
            && recipe
                .child_counts
                .iter()
                .all(|count| *count > 0 && cohorts.contains_key(count)),
        "child counts need explicit birth cohorts from the source plan"
    );
    let subset_count = |count: usize| {
        1usize
            .checked_shl(u32::try_from(count).ok()?)
            .map(|total| total - 1)
    };
    let selection_count = subset_count(recipe.lives.len())
        .and_then(|groups| groups.checked_mul(subset_count(recipe.child_counts.len())?));
    ensure!(
        selection_count
            .is_some_and(|count| (1..=crate::capacity::MAX_SELECTION_SETS).contains(&count)),
        "invalid selection sets: recipe exceeds the supported selection count"
    );
    let mut base = source.clone();
    for streams in base["expenses"]
        .as_object_mut()
        .context("missing source expense classes")?
        .values_mut()
    {
        for line in streams
            .as_array_mut()
            .context("source expenses must be a list")?
        {
            if line["end_year"] == model.cost_calendar_end {
                line["end_year"] = json!(recipe.spending_end_year);
            }
        }
    }
    for phase in list(&mut base, "housing_needs")? {
        if phase["phase"] == "empty_nest" {
            phase["end_year"] = json!(recipe.spending_end_year);
        }
    }
    let gifts = stage_gifts(&out, &mut base, &recipe)?;
    let mut lives = Vec::new();
    let mut cases = Vec::new();
    for raw_life in &recipe.lives {
        for count in &recipe.child_counts {
            let (mut plan, mut life) = stage_life(
                &base,
                raw_life,
                &cohorts[count],
                recipe.children_per_bedroom,
                recipe.housing_move_year,
                recipe.housing_outcomes.as_deref(),
                &model,
            )?;
            if recipe.family_spending.is_some() {
                scale(&mut plan, &mut life, &model)?;
            }
            shared_gift(&mut plan, &mut life, *count, &gifts)?;
            make_cases(&out, &life, &plan, &recipe, &mut cases)?;
            lives.push(life);
        }
    }
    let groups = recipe
        .lives
        .iter()
        .map(|life| text(life, "id"))
        .collect::<Result<Vec<_>>>()?;
    let mut selection_sets = Vec::new();
    for groups in subsets(&groups) {
        for counts in subsets(&recipe.child_counts) {
            let selected = lives
                .iter()
                .filter(|life| {
                    groups.contains(&life["group_id"].as_str().unwrap_or_default())
                        && life["family"]["child_count"].as_u64().is_some_and(|count| {
                            usize::try_from(count).is_ok_and(|count| counts.contains(&count))
                        })
                })
                .map(|life| &life["id"])
                .collect::<Vec<_>>();
            selection_sets.push(selected);
        }
    }
    let mut files = BTreeMap::new();
    hash_files(&out, &out, &mut files)?;
    let revision = match source_revision.filter(|revision| !revision.is_empty()) {
        Some(revision) => revision,
        None => hash(&std::env::current_exe()?)?,
    };
    let start = recipe.spending_start_year;
    let end = recipe.spending_end_year;
    let gifts_description = if gifts.is_empty() {
        ""
    } else {
        "One family gift is split equally when the youngest child turns 30; the preview models it as a single January transfer in that calendar year. "
    };
    let move_year = recipe.housing_move_year.unwrap_or(model.housing_move_year);
    let commitment = format!(
        "All staged essential and flexible spending during adult lifetimes, including planned lifestyle, child support, {} source-template gifts per child and the selected housing commitment. {gifts_description}Gifts guaranteed after both adults die require an additional estate constraint. Housing assumes {} child(ren) per bedroom plus one adult bedroom; a detached home has at least three bedrooms. The {move_year} move is sized for the declared family and downsizing follows the youngest child reaching {}. Ongoing expenses and empty-nest housing extend beyond the source calendar cutoff of {} to the spending horizon. The preview retains a priced housing ladder when housing outcomes are enabled; legacy capacity studies keep one selected rung. The canonical plan is unchanged.",
        recipe.gifts,
        recipe.children_per_bedroom,
        model.family_spending.leave_age,
        model.cost_calendar_end
    );
    let manifest = json!({
        "schema_version":2, "selection_sets":selection_sets, "as_of":text(&source,"evaluation_date")?,
        "source_plan":"source.yaml", "source_plan_sha256":hash(&out.join("source.yaml"))?, "source_revision":revision,
        "spending_description": format!("Steady additional monthly consumption from January {start}, in evaluation-date CAD; continues while an adult is alive through {end}"),
        "commitment_description":commitment, "preferences_confirmed":recipe.preferences_confirmed,
        "max_cut_probability":recipe.max_cut_probability,"cut_dust_usd":0.01,"lives":lives,
        "assumptions":["reference","equity_real_2pct"],"cases":cases,
        "spending_start_year":start,"spending_end_year":end, "stock_percentages":recipe.stock_percentages,
        "extra_monthly_cad":recipe.extra_monthly_cad,"search_seeds":recipe.search_seeds,"validation_seeds":recipe.validation_seeds,
        "files":files,
    });
    write_json(&out.join("manifest.json"), &manifest)?;
    Ok(
        json!({"study":out,"cases":cases.len(),"preferences_confirmed":recipe.preferences_confirmed}),
    )
}
