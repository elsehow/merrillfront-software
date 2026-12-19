//! Plan fields that served only the retired goal scorecard. A plan that still
//! names one loads as before: the field is read and ignored, and the loader
//! says so on stderr, the way it reports other fields it reads but does not
//! use.

use serde_yaml::Value;

/// What a retired field was for, as the warning says it.
const WHY: &str = "served only the retired goal scorecard (production no longer scores goals)";

/// Each retired field the plan names, by where it is: `goals.<id>.jnd`,
/// `goals.<id>.natural_unit`, `goals.<id>.unit`, `goals.<id>.grade_own`,
/// `housing_needs.<phase>.own_jnd`, `housing_needs.<phase>.flex_tiers.<n>.jnd`,
/// `housing_needs.<phase>.flex_tiers.<n>.unit`. Tiers count from 1, as grades do.
pub fn named(contents: &str) -> Vec<String> {
    let Ok(plan) = serde_yaml::from_str::<Value>(contents) else {
        return Vec::new();
    };
    let name = |item: &Value, key: &str, index: usize| {
        item.get(key)
            .and_then(Value::as_str)
            .map_or_else(|| index.to_string(), str::to_owned)
    };
    let list = |value: Option<&Value>| {
        value
            .and_then(Value::as_sequence)
            .cloned()
            .unwrap_or_default()
    };
    let mut found = Vec::new();
    for (i, goal) in list(plan.get("goals")).iter().enumerate() {
        for field in ["jnd", "natural_unit", "unit", "grade_own"] {
            if goal.get(field).is_some() {
                found.push(format!("goals.{}.{field}", name(goal, "id", i)));
            }
        }
    }
    for (i, phase) in list(plan.get("housing_needs")).iter().enumerate() {
        let phase_name = name(phase, "phase", i);
        if phase.get("own_jnd").is_some() {
            found.push(format!("housing_needs.{phase_name}.own_jnd"));
        }
        for (n, tier) in list(phase.get("flex_tiers")).iter().enumerate() {
            for field in ["jnd", "unit"] {
                if tier.get(field).is_some() {
                    found.push(format!(
                        "housing_needs.{phase_name}.flex_tiers.{}.{field}",
                        n + 1
                    ));
                }
            }
        }
    }
    found
}

/// Tell the user, once per plan read, which retired fields it names.
pub fn warn(path: &std::path::Path, contents: &str) {
    let found = named(contents);
    if !found.is_empty() {
        eprintln!(
            "plan-loader: warning: {}: {} {WHY}; ignored",
            path.display(),
            found.join(", ")
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const PLAN: &str = r#"
evaluation_date: 2026-01-01
tax: proportional
initial_wealth: 1000000
members:
  - {name: alice, birth_year: 1960, sex: female}
income: []
expenses:
  essential: []
  flexible:
    - {name: travel, amount_per_yr: 1000, end_year: 2028}
goals:
  - id: travel
    priority: 1
    jnd: 0.03
    natural_unit: {kind: count, basis: 22}
    unit: {kind: fraction_of_cost_funded}
    binds: [{lines: [travel]}]
"#;

    fn current() -> String {
        PLAN.replace("    jnd: 0.03\n", "")
            .replace("    natural_unit: {kind: count, basis: 22}\n", "")
            .replace("    unit: {kind: fraction_of_cost_funded}\n", "")
    }

    #[test]
    fn a_plan_naming_a_retired_field_loads_and_says_which() {
        assert_eq!(
            named(PLAN),
            vec![
                "goals.travel.jnd",
                "goals.travel.natural_unit",
                "goals.travel.unit"
            ]
        );
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("plan.yaml");
        std::fs::write(&path, PLAN).unwrap();
        let named = crate::load_plan_schema_from(&path, path.parent()).unwrap();
        let current_path = dir.path().join("current.yaml");
        std::fs::write(&current_path, current()).unwrap();
        let unnamed = crate::load_plan_schema_from(&current_path, current_path.parent()).unwrap();
        assert_eq!(named.goals, unnamed.goals);
        assert!(super::named(&current()).is_empty());
    }

    #[test]
    fn housing_fields_are_named_by_phase_and_grade() {
        let yaml = "housing_needs:\n  - phase: family\n    own_jnd: 0.03\n    flex_tiers:\n      - {priority: 2, unit: {kind: fraction_of_cost_funded}}\n      - {priority: 3, jnd: 0.05}\n";
        assert_eq!(
            named(yaml),
            vec![
                "housing_needs.family.own_jnd",
                "housing_needs.family.flex_tiers.1.unit",
                "housing_needs.family.flex_tiers.2.jnd"
            ]
        );
        let goal = "goals:\n  - {id: home, priority: 1, binds: [], grade_own: {window_start_year: 2029, sale_year: 2040}}\n";
        assert_eq!(named(goal), vec!["goals.home.grade_own"]);
    }
}
