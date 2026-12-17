//! Present complete native observations using the existing Plan and Check statistics.

use std::collections::BTreeMap;

use anyhow::{Context, Result, ensure};
use chrono::{Datelike, NaiveDate};
use clap::ValueEnum;
use serde_json::{Value, json};

use super::{array, number, text};

#[derive(Clone, Copy, ValueEnum)]
pub enum Measure {
    Life,
    Plan,
}

pub fn evaluate(measure: Measure, input: Value) -> Result<Value> {
    match measure {
        Measure::Life => life_case(&input),
        Measure::Plan => plan(&input),
    }
}

fn distribution(mut values: Vec<f64>) -> Result<Value> {
    if values.is_empty() {
        return Ok(Value::Null);
    }
    ensure!(
        values.iter().all(|value| value.is_finite()),
        "Nonfinite native observation"
    );
    values.sort_by(f64::total_cmp);
    let count = values.len();
    let quantile = |decile| {
        let rank: usize = (count - 1) * decile;
        let (index, weight) = (rank / 10, rank % 10);
        if weight == 0 {
            values[index]
        } else {
            (values[index] * (10 - weight) as f64 + values[index + 1] * weight as f64) / 10.0
        }
    };
    Ok(json!({
        "count":count,"mean":compensated(values.iter().copied()) / count as f64,
        "p10":quantile(1),"p50":quantile(5),"p90":quantile(9),
    }))
}

fn compensated(values: impl IntoIterator<Item = f64>) -> f64 {
    let (mut sum, mut correction) = (0.0_f64, 0.0);
    for value in values {
        let next = sum + value;
        correction += if sum.abs() >= value.abs() {
            (sum - next) + value
        } else {
            (value - next) + sum
        };
        sum = next;
    }
    sum + correction
}

fn column(rows: &[Value], key: &str) -> Result<Vec<f64>> {
    rows.iter().map(|row| number(row, key)).collect()
}

fn annual_essentials(paths: &[Value]) -> Result<Value> {
    let mut worst = Vec::new();
    for path in paths {
        let Some(periods) = path["details"]["essential_periods"].as_array() else {
            return Ok(Value::Null);
        };
        let calendar = array(path, "flexible_spending_periods")?;
        let lifespan = path["lifespan_months"]
            .as_u64()
            .context("missing native lifespan")?;
        ensure!(
            periods.len() as u64 == lifespan
                && calendar.len() == periods.len()
                && periods
                    .iter()
                    .enumerate()
                    .all(|(index, period)| period["month"] == index),
            "Annual essentials require every lived native month"
        );
        let mut years = BTreeMap::<i64, (f64, f64)>::new();
        for (period, month) in periods.iter().zip(calendar) {
            let need = number(period, "need_usd")?;
            let shortfall = number(period, "shortfall_usd")?;
            ensure!(
                (0.0..=need).contains(&shortfall),
                "Invalid native essential period"
            );
            let year = month["year"]
                .as_i64()
                .context("invalid native calendar year")?;
            let totals = years.entry(year).or_default();
            totals.0 += need;
            totals.1 += shortfall;
        }
        worst.push(
            years
                .values()
                .map(|&(need, shortfall)| if need > 0.0 { shortfall / need } else { 0.0 })
                .fold(0.0, f64::max),
        );
    }
    let affected = worst.iter().filter(|&&fraction| fraction > 0.01).count();
    Ok(
        json!({"threshold_fraction":0.01,"paths":paths.len(),"paths_with_year_above_threshold":affected,"worst_year_fraction":distribution(worst)?}),
    )
}

fn life_case(life: &Value) -> Result<Value> {
    ensure!(
        life["kind"] == "conditional_policy_life_observations"
            && life["execution_authority"] == false,
        "Complete native life observations required"
    );
    let paths = array(life, "paths")?;
    ensure!(
        !paths.is_empty(),
        "Complete native life observations required"
    );
    let budgets = paths
        .iter()
        .filter(|path| !path["opening_budget"].is_null())
        .map(|path| &path["opening_budget"])
        .collect::<Vec<_>>();
    let complete = budgets.len() == paths.len();
    let funded = budgets
        .iter()
        .filter(|budget| budget["current_targets_funded"] == true)
        .count();
    let budget = |key| -> Result<_> {
        distribution(
            budgets
                .iter()
                .map(|budget| number(budget, key))
                .collect::<Result<_>>()?,
        )
    };
    let mut months = BTreeMap::<(i64, i64), (Vec<f64>, Vec<f64>)>::new();
    let mut flexible = Vec::new();
    let mut shortfall = 0;
    for path in paths {
        let planned = number(path, "flexible_planned_usd")?;
        flexible.push(if planned > 0.0 {
            number(path, "flexible_paid_usd")? / planned
        } else {
            1.0
        });
        shortfall += usize::from(number(path, "essential_shortfall_usd")? > 0.0);
        for month in array(path, "flexible_spending_periods")? {
            let year = month["year"]
                .as_i64()
                .context("invalid native calendar year")?;
            let month_number = month["month"]
                .as_i64()
                .context("invalid native calendar month")?;
            let values = months.entry((year, month_number)).or_default();
            values.0.push(number(month, "planned_flex")?);
            values.1.push(number(month, "realized_flex_plus_disc")?);
        }
    }
    let months = months.into_iter().map(|((year, month), (planned, realized))| {
        Ok(json!({
            "year":year, "month":month,"alive_paths":planned.len(),
            "planned_flexible_usd":distribution(planned)?,"realized_flexible_usd":distribution(realized)?,
        }))
    }).collect::<Result<Vec<_>>>()?;
    Ok(json!({
        "life_id":life["life"],"paths":paths.len(),"flexible_paid_fraction":distribution(flexible)?,
        "terminal_wealth_usd":distribution(column(paths,"terminal_wealth_usd")?)?,
        "opening":{"observed_paths":budgets.len(),"funded_paths":funded,
            "extra_after_scheduled_usd":if complete && funded==paths.len() { budget("extra_after_scheduled_usd")? } else { Value::Null },
            "essential_target_usd":if complete { budget("essential_target_usd")? } else { Value::Null },
            "flexible_target_usd":if complete { budget("flexible_target_usd")? } else { Value::Null }},
        "essential_shortfall_paths":shortfall, "annual_essentials":annual_essentials(paths)?,"months":months,
        "binding_sha256":life["binding_sha256"],"completion_sha256":life["completion_sha256"],
    }))
}

fn plan(input: &Value) -> Result<Value> {
    let mut paths = Vec::new();
    for row in array(input, "rows")? {
        let outcomes = &row["path_outcomes"];
        let origin =
            NaiveDate::parse_from_str(text(&outcomes["worlds"], "evaluation_date")?, "%Y-%m-%d")?;
        for path in array(outcomes, "paths")? {
            let mut observation = path["observation"].clone();
            let lifespan = observation["lifespan_months"]
                .as_u64()
                .context("missing native lifespan")?;
            let calendar = (0..lifespan).map(|month| {
                let offset = u64::from(origin.month0()) + month;
                json!({"year": i64::from(origin.year()) + (offset / 12) as i64,"month":offset % 12 + 1})
            }).collect::<Vec<_>>();
            observation["world_id"] = path["world_id"].clone();
            observation["flexible_spending_periods"] = json!(calendar);
            paths.push(observation);
        }
    }
    ensure!(
        !paths.is_empty()
            && paths
                .iter()
                .map(|path| &path["world_id"])
                .eq(array(input, "worlds")?),
        "Native Plan observations do not cover the complete bound roster"
    );
    let essentials = annual_essentials(&paths)?;
    let affected = essentials["paths_with_year_above_threshold"].as_u64();
    let planned = compensated(column(&paths, "flexible_planned_usd")?);
    let paid = compensated(column(&paths, "flexible_paid_usd")?);
    Ok(json!({
        "ess":affected.map(|value| 100.0 * value as f64 / paths.len() as f64),
        "flex":(planned > 0.0).then(||100.0 * paid / planned),
        "flex_statistic":"flexible_paid_over_planned_all_paths","essentials":essentials,"paths":paths.len(),
        "terminal_wealth_usd":distribution(column(&paths,"terminal_wealth_usd")?)?,
        "detail":null,"unavailable_details":["gift_per_child","housing_choice_probabilities"],
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn uses_complete_observations_and_calendar_years() {
        let mut life = json!({
            "kind":"conditional_policy_life_observations","execution_authority":false,"life":"a",
            "binding_sha256":"a","completion_sha256":"b","paths":[]
        });
        for (index, amount) in [0.0_f64, 10.0, 1000.0].into_iter().enumerate() {
            life["paths"].as_array_mut().unwrap().push(json!({
                "lifespan_months":2, "essential_shortfall_usd":if index==0 {2.0} else {0.0},
                "flexible_planned_usd":20,"flexible_paid_usd":amount.min(20.0),"terminal_wealth_usd":1000*index,
                "opening_budget":{"essential_target_usd":100,"flexible_target_usd":20,
                    "current_targets_funded":true,"extra_after_scheduled_usd":amount},
                "details":{"essential_periods":[{"month":0,"need_usd":100,"shortfall_usd":if index==0 {2} else {0}},
                    {"month":1,"need_usd":1000,"shortfall_usd":0}]},
                "flexible_spending_periods":[{"year":2026,"month":12,"planned_flex":20,"realized_flex_plus_disc":amount},
                    {"year":2027,"month":1,"planned_flex":20,"realized_flex_plus_disc":amount}],
            }));
        }
        let result = life_case(&life).unwrap();
        assert_eq!(result["opening"]["extra_after_scheduled_usd"]["p50"], 10.0);
        assert_eq!(result["flexible_paid_fraction"]["p50"], 0.5);
        assert_eq!(result["terminal_wealth_usd"]["p50"], 1000.0);
        assert_eq!(
            result["annual_essentials"]["paths_with_year_above_threshold"],
            1
        );
        assert_eq!(
            result["months"][0]["realized_flexible_usd"]["mean"],
            1010.0 / 3.0
        );
        for budget in [
            Value::Null,
            json!({"current_targets_funded":false,"essential_target_usd":100,"flexible_target_usd":20}),
        ] {
            life["paths"][0]["opening_budget"] = budget.clone();
            life["paths"][0]["flexible_planned_usd"] = json!(0);
            let result = life_case(&life).unwrap();
            assert!(result["opening"]["extra_after_scheduled_usd"].is_null());
            assert_eq!(result["opening"]["funded_paths"], 2);
            assert_eq!(
                result["opening"]["observed_paths"],
                if budget.is_null() { 2 } else { 3 }
            );
            assert_eq!(result["flexible_paid_fraction"]["mean"], 2.5 / 3.0);
        }
        life["paths"][0]["details"]["essential_periods"]
            .as_array_mut()
            .unwrap()
            .pop();
        assert!(
            life_case(&life)
                .unwrap_err()
                .to_string()
                .contains("every lived")
        );
    }

    #[test]
    fn plan_pools_budgets_and_requires_ordered_bound_roster() {
        let mut input = json!({"worlds":[14,15],"rows":[{"path_outcomes":{
        "worlds":{"evaluation_date":"2026-12-01"},
        "paths":[
            {"world_id":14,"observation":{"lifespan_months":2,"flexible_planned_usd":10,"flexible_paid_usd":0,
                "terminal_wealth_usd":1000,"details":{"essential_periods":[{"month":0,"need_usd":100,"shortfall_usd":2},{"month":1,"need_usd":1000,"shortfall_usd":0}]}}},
            {"world_id":15,"observation":{"lifespan_months":1,"flexible_planned_usd":90,"flexible_paid_usd":90,
                "terminal_wealth_usd":3000,"details":{"essential_periods":[{"month":0,"need_usd":100,"shortfall_usd":0}]}}}
        ]}}]});
        let result = plan(&input).unwrap();
        assert_eq!(result["ess"], 50.0);
        assert_eq!(result["flex"], 90.0);
        assert_eq!(result["terminal_wealth_usd"]["p50"], 2000.0);
        assert!(result["detail"].is_null());
        input["worlds"] = json!([15, 14]);
        assert!(
            plan(&input)
                .unwrap_err()
                .to_string()
                .contains("bound roster")
        );
    }
}
