use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, bail, ensure};
use serde::Deserialize;
use serde_json::{Value, json};

use super::{array, list, number, text, year, yearly};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Model {
    pub salary_stream: String,
    pub salary_end_min: i32,
    pub salary_end_max: i32,
    pub cost_calendar_end: i32,
    pub housing_move_year: i32,
    pub rent_location: String,
    pub purchase_location: String,
    pub family_spending: FamilySpending,
    pub limitations: BTreeMap<String, Value>,
}

#[derive(Deserialize)]
pub struct FamilySpending {
    adults: f64,
    pub leave_age: i32,
    scalable_shares: BTreeMap<String, f64>,
    lifestyle_age_weights: Vec<(i32, f64)>,
    travel_age_weights: Vec<(i32, f64)>,
    assumptions: Vec<Value>,
}

impl Model {
    pub fn validate(&self) -> Result<()> {
        ensure!(
            !self.salary_stream.is_empty(),
            "Incomplete explicit life model"
        );
        let s = &self.family_spending;
        ensure!(
            s.adults > 0.0 && s.leave_age >= 1,
            "Family scaling needs positive adult count and leaving age"
        );
        for bands in [&s.lifestyle_age_weights, &s.travel_age_weights] {
            ensure!(
                bands.last().is_some_and(|(age, _)| *age >= s.leave_age)
                    && bands.iter().all(|&(age, weight)| age > 0 && weight >= 0.0)
                    && bands.windows(2).all(|pair| pair[0].0 < pair[1].0),
                "Age weights must cover the declared dependent ages"
            );
        }
        Ok(())
    }
}

fn named<'a>(rows: &'a mut [Value], key: &str, name: &str) -> Result<&'a mut Value> {
    rows.iter_mut()
        .find(|row| row[key] == name)
        .with_context(|| format!("missing {key} {name}"))
}

pub fn stage_life(
    source: &Value,
    declaration: &Value,
    cohort: &[Value],
    children_per_bedroom: usize,
    move_year: Option<i32>,
    housing_outcomes: Option<&str>,
    model: &Model,
) -> Result<(Value, Value)> {
    let mut plan = source.clone();
    let mut life = declaration.clone();
    plan["children"]["cohort"] = json!(cohort);
    let count = cohort.len();
    let bedrooms = 1 + count.div_ceil(children_per_bedroom);
    let birth_years = cohort
        .iter()
        .map(|child| year(child, "birth_year"))
        .collect::<Result<Vec<_>>>()?;
    let empty = birth_years
        .iter()
        .max()
        .context("life needs a declared birth cohort")?
        .checked_add(model.family_spending.leave_age)
        .context("empty nest year overflow")?;
    let salary_year = year(declaration, "salary_end_year")?;
    let mut salaries = list(&mut plan, "income")?
        .iter_mut()
        .filter(|row| row["name"] == model.salary_stream);
    let salary = salaries
        .next()
        .context("life needs a salary end year within the explicit model range")?;
    ensure!(
        salaries.next().is_none()
            && (model.salary_end_min..=model.salary_end_max).contains(&salary_year),
        "life needs a salary end year within the explicit model range"
    );
    salary["end_year"] = json!(salary_year);
    let plan_object = plan.as_object_mut().context("plan must be a mapping")?;
    plan_object.remove("uncertainty");
    plan_object.remove("plan_view_axes");
    let phases = list(&mut plan, "housing_needs")?;
    if let Some(move_year) = move_year {
        named(phases, "phase", "current")?["end_year"] = json!(move_year - 1);
    }
    named(phases, "phase", "empty_nest")?["start_year"] = json!(empty);
    let maximum_priority = if housing_outcomes == Some("nice_then_office") {
        array(source, "goals")?
            .iter()
            .chain(
                array(source, "housing_needs")?
                    .iter()
                    .filter_map(|phase| phase["flex_tiers"].as_array())
                    .flatten(),
            )
            .filter_map(|row| row["priority"].as_i64())
            .max()
            .context("missing housing or goal priority")?
    } else {
        0
    };
    let family = named(phases, "phase", "family")?;
    let tiers = family
        .as_object_mut()
        .context("family housing phase must be a mapping")?
        .remove("flex_tiers")
        .and_then(|value| value.as_array().cloned())
        .context("family needs saved housing tiers")?;
    if let Some(move_year) = move_year {
        family["start_year"] = json!(move_year);
    }
    let move_year = year(family, "start_year")?;
    family["end_year"] = json!(empty - 1);
    family["spec"]["beds"] = json!(bedrooms);
    let home = text(declaration, "home")?;
    let (mut home_bedrooms, mut description) = match home {
        "rent" => {
            family["rent_only"] = json!(true);
            family.as_object_mut().unwrap().remove("own_priority");
            (
                bedrooms,
                format!(
                    "Rent a {bedrooms}-bedroom {} condo from {move_year}; downsize in {empty}",
                    model.rent_location
                ),
            )
        }
        "condo" | "house" => {
            let detached = home == "house";
            let beds = if detached { bedrooms.max(3) } else { bedrooms };
            let mut tier = tiers
                .get(if detached { 2 } else { 0 })
                .context("missing selected housing tier")?
                .clone();
            resize(&mut tier, beds);
            set_window(&mut tier, move_year);
            family["flex_tiers"] = json!([tier]);
            family["own_priority"] = json!(12);
            let name = if detached { "detached home" } else { "condo" };
            (
                beds,
                format!(
                    "Buy a {beds}-bedroom {} {name} in {move_year}; downsize to renting in {empty}",
                    model.purchase_location
                ),
            )
        }
        _ => bail!("unknown home choice"),
    };
    if let Some(ladder) = housing_outcomes {
        let mut candidates = match ladder {
            "needs_then_quality" | "nice_then_office" => {
                let start = if bedrooms <= 3 { 0 } else { 2 };
                tiers
                    .iter()
                    .skip(start)
                    .take(2)
                    .cloned()
                    .map(|mut tier| {
                        resize(&mut tier, bedrooms);
                        tier
                    })
                    .collect()
            }
            "saved_ladder" => tiers
                .iter()
                .filter(|tier| {
                    tier["rent_spec"]["beds"]
                        .as_u64()
                        .is_some_and(|n| n >= bedrooms as u64)
                })
                .cloned()
                .collect::<Vec<_>>(),
            _ => bail!("unknown housing outcome ladder"),
        };
        if ladder == "nice_then_office" {
            let index = match bedrooms {
                2 => 1,
                3 => 3,
                _ => 4,
            };
            let mut office = tiers
                .get(index)
                .context("missing office housing tier")?
                .clone();
            resize(&mut office, bedrooms + 1);
            for key in ["rent_spec", "buy_spec"] {
                ensure!(
                    number(&office[key], "niceness_percentile")? >= 75.0,
                    "office stretch must preserve at least p75 niceness"
                );
            }
            office["priority"] = json!(1 + maximum_priority);
            candidates.push(office);
        }
        home_bedrooms = candidates
            .iter_mut()
            .map(|tier| {
                set_window(tier, move_year);
                tier["buy_spec"]["beds"]
                    .as_u64()
                    .context("invalid housing offer")
            })
            .collect::<Result<Vec<_>>>()?
            .into_iter()
            .max()
            .context("no saved ladder fits the family")? as usize;
        family["flex_tiers"] = json!(candidates);
        let verb = if home == "rent" { "Rent" } else { "Buy" };
        description = format!(
            "{verb} a family home from {move_year}; {bedrooms} bedrooms needed; downsize in {empty}"
        );
    }
    let limitations = [
        (count > 1, "additional_children"),
        (bedrooms >= 4, "large_condo"),
    ]
    .into_iter()
    .filter(|(required, _)| *required)
    .map(|(_, key)| {
        model
            .limitations
            .get(key)
            .with_context(|| format!("missing housing limitation {key}"))
    })
    .collect::<Result<Vec<_>>>()?;
    let group = text(declaration, "id")?;
    life["id"] = json!(format!("{group}kids{count}"));
    life["group_id"] = json!(group);
    life["housing_description"] = json!(description);
    life["housing_outcomes"] = json!(housing_outcomes);
    life["input_limitations"] = json!(limitations);
    life["family"] = json!({
        "child_count": count, "birth_years": birth_years, "children_per_bedroom": children_per_bedroom,
        "floor_bedrooms": bedrooms, "home_bedrooms": home_bedrooms, "move_year":move_year,
        "empty_nest_year": empty, "leave_age": model.family_spending.leave_age
    });
    Ok((plan, life))
}

fn resize(tier: &mut Value, bedrooms: usize) {
    for key in ["rent_spec", "buy_spec"] {
        tier[key]["beds"] = json!(bedrooms);
    }
}

fn set_window(tier: &mut Value, year: i32) {
    tier["window_start_year"] = json!(year);
    tier["window_end_year"] = json!(year);
}

fn growth(stream: &Value, years: i32) -> Result<f64> {
    let rate = if stream.get("real_growth_rate").is_some() {
        number(stream, "real_growth_rate")?
    } else {
        0.0
    };
    Ok((1.0 + rate).powi(years))
}

fn names(rows: &[Value]) -> Vec<Value> {
    rows.iter().map(|row| row["name"].clone()).collect()
}

pub fn scale(plan: &mut Value, life: &mut Value, model: &Model) -> Result<()> {
    let scaling = &model.family_spending;
    let evaluation_year = yearly(plan)?;
    let births: Vec<i32> = serde_json::from_value(life["family"]["birth_years"].clone())?;
    let empty = year(&life["family"], "empty_nest_year")?;
    let streams = list(&mut plan["expenses"], "flexible")?;
    let mut replacements = BTreeMap::new();
    let mut lifestyle_family = Vec::new();
    let mut lifestyle_empty = Vec::new();
    let mut recurring_names = Vec::new();
    // Historical recipes declare these three streams in this order; preserve
    // the manifest order even when JSON map serialization changes.
    let ordered = [
        "luxe_essentials",
        "family_trip_domestic",
        "family_trip_intl_a",
    ];
    let stream_names = ordered
        .into_iter()
        .filter(|name| scaling.scalable_shares.contains_key(*name))
        .chain(
            scaling
                .scalable_shares
                .keys()
                .map(String::as_str)
                .filter(|name| !ordered.contains(name)),
        );
    for name in stream_names {
        let share = scaling.scalable_shares[name];
        let original = streams
            .iter()
            .find(|row| row["name"] == name)
            .with_context(|| format!("missing scalable expense {name}"))?;
        let start = if original.get("start_year").is_some() {
            year(original, "start_year")?
        } else {
            evaluation_year
        };
        let lifestyle = name == "luxe_essentials";
        let end = if lifestyle {
            year(original, "end_year")?
        } else {
            empty - 1
        };
        let bands = if lifestyle {
            &scaling.lifestyle_age_weights
        } else {
            &scaling.travel_age_weights
        };
        let mut rows = Vec::new();
        for year in start..=end {
            let ages = births
                .iter()
                .map(|birth| year - birth)
                .filter(|age| (0..scaling.leave_age).contains(age))
                .collect::<Vec<_>>();
            let weight: f64 = ages
                .iter()
                .map(|age| {
                    bands
                        .iter()
                        .find(|(end, _)| age < end)
                        .map_or(0.0, |(_, weight)| *weight)
                })
                .sum();
            let factor = 1.0 + share * weight / scaling.adults;
            let mut row = original.clone();
            row["name"] = json!(format!("{name}_{year}"));
            row["start_year"] = json!(year);
            row["end_year"] = json!(year);
            row["amount_per_yr"] = json!(
                number(original, "amount_per_yr")? * growth(original, year - start)? * factor
            );
            row["real_growth_rate"] = json!(0);
            row["description"] = json!(format!(
                "Age-scaled household budget for {year}; {} children at home. Two-adult observed base; {:.0}% varies with diners/travellers.",
                ages.len(),
                share * 100.0
            ));
            if lifestyle {
                if year < empty {
                    &mut lifestyle_family
                } else {
                    &mut lifestyle_empty
                }
                .push(row["name"].clone());
            }
            recurring_names.push(row["name"].clone());
            rows.push(row);
        }
        replacements.insert(name, rows);
    }
    *streams = std::mem::take(streams)
        .into_iter()
        .flat_map(|stream| {
            stream["name"]
                .as_str()
                .and_then(|name| replacements.get(name))
                .cloned()
                .unwrap_or_else(|| vec![stream])
        })
        .collect();
    life["recurring_line_names"] = json!(recurring_names);
    life["family_spending_assumptions"] = json!(scaling.assumptions);

    let couple = named(streams, "name", "empty_nest_travel")?;
    couple["amount_per_yr"] = json!(
        number(couple, "amount_per_yr")? * growth(couple, empty - year(couple, "start_year")?)?
    );
    couple["start_year"] = json!(empty);
    let goals = list(plan, "goals")?;
    for goal in goals.iter_mut() {
        if let Some(binds) = goal.get_mut("binds").and_then(Value::as_array_mut) {
            for binding in binds {
                if let Some(lines) = binding.get_mut("lines").and_then(Value::as_array_mut) {
                    *lines = std::mem::take(lines)
                        .into_iter()
                        .flat_map(|line| {
                            line.as_str()
                                .and_then(|name| replacements.get(name))
                                .map(|rows| names(rows))
                                .unwrap_or_else(|| vec![line])
                        })
                        .collect();
                }
            }
        }
        goal["priority"] = json!(2 * year(goal, "priority")?);
    }
    let luxe = named(goals, "id", "luxe")?;
    luxe["label"] = json!("Everyday lifestyle · family years");
    luxe["binds"] = json!([{"lines": lifestyle_family}]);
    let mut after = luxe.clone();
    after["id"] = json!("luxe_empty_nest");
    after["label"] = json!("Everyday lifestyle · empty nest");
    after["binds"] = json!([{"lines": lifestyle_empty}]);
    after["priority"] = json!(1 + year(&after, "priority")?);
    goals.push(after);
    let international = named(goals, "id", "travel")?;
    international["id"] = json!("travel_international");
    international["label"] = json!("International family trips");
    international["binds"] = json!([{"lines": names(replacements.get("family_trip_intl_a").context("missing international travel")?)}]);
    let mut domestic = international.clone();
    domestic["id"] = json!("travel_domestic");
    domestic["label"] = json!("Domestic family trips");
    domestic["priority"] = json!(1 + year(&domestic, "priority")?);
    domestic["binds"] = json!([{"lines": names(replacements.get("family_trip_domestic").context("missing domestic travel")?)}]);
    goals.push(domestic);
    let priorities = goals
        .iter()
        .map(|goal| year(goal, "priority"))
        .collect::<Result<BTreeSet<_>>>()?;
    ensure!(
        priorities.len() == goals.len(),
        "family goal priorities must remain distinct"
    );
    for name in ["early_childhood", "schooling"] {
        let goal = named(goals, "id", name)?;
        let binds = array(goal, "binds")?
            .iter()
            .map(|binding| array(binding, "per_child_lines"))
            .collect::<Result<Vec<_>>>()?
            .into_iter()
            .flatten()
            .map(|line| json!({"per_child_claimant_line":line}))
            .collect::<Vec<_>>();
        goal["binds"] = json!(binds);
    }
    for phase in list(plan, "housing_needs")? {
        if !phase["own_priority"].is_null() {
            phase["own_priority"] = json!(2 * year(phase, "own_priority")?);
        }
        if let Some(tiers) = phase.get_mut("flex_tiers").and_then(Value::as_array_mut) {
            for tier in tiers {
                tier["priority"] = json!(2 * year(tier, "priority")?);
            }
        }
    }
    Ok(())
}
