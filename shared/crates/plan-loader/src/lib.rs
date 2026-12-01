//! `plan-loader` — parse a household YAML plan-spec into an
//! `EventLog::in_memory()` + identifiers.
//!
//! Phase 4 + Phase 5 share this loader; the Phase 5 CLI uses it as
//! the primary input mechanism. Format is the v0.10.1 alpha
//! `config/household.yaml` structure minus the v0.10.1-specific
//! `policy:` block (which is captured-and-discarded).

use std::fs;
use std::path::Path;
use thiserror::Error;

pub mod broker_cash;
mod broker_evidence;
pub mod children;
pub mod compile;
pub mod descendants;
pub mod fingerprint;
pub mod housing_assumptions;
mod opening_basis;
pub mod priority_edit;
pub mod retirement;
pub mod schema;

pub use children::{ChildDependentTemplate, ChildrenError};
pub use compile::{
    AccountAllocation, BuyRungDisplay, ChildPlanData, CompileError, CompiledPlan,
    account_allocation, buy_rung_display_catalogue,
};
pub use descendants::DescendantTemplate;
pub use fingerprint::{FingerprintError, plan_fingerprint, scoring_inputs_sha256};
pub use housing_assumptions::HousingAssumptions;
pub use priority_edit::{PriorityEditError, current_priorities, set_goal_priorities};

use crate::descendants::expand_descendants;

#[derive(Debug, Error)]
pub enum LoaderError {
    #[error("retirement facts: {0}")]
    Retirement(#[from] retirement::RetirementFactsError),
    #[error("io: {0}")]
    Io(#[from] std::io::Error),
    #[error("yaml parse: {0}")]
    Yaml(#[from] serde_yaml::Error),
    #[error("compile: {0}")]
    Compile(#[from] CompileError),
    #[error("descendant expansion: {0}")]
    Expansion(#[from] descendants::ExpansionError),
    #[error("children: {0}")]
    Children(#[from] ChildrenError),
}

pub fn load_plan(path: impl AsRef<Path>) -> Result<CompiledPlan, LoaderError> {
    let path = path.as_ref();
    load_plan_from(path, path.parent())
}

/// Like [`load_plan`] but resolves relative file references (`lots_file:` and the
/// parametric children `template:`) against `base_dir` instead of the YAML file's
/// own parent directory.
///
/// ADR 0099 `expand-uncertainty` writes throwaway plan instances into a scratch
/// `--out` dir, but each instance still references the SOURCE plan's `lots/` CSVs
/// and child templates by their original *relative* paths. The scorer loads such
/// an instance with `base_dir` set to the source plan's directory (derivable from
/// `ensemble.json`'s `base_plan`), so the refs resolve — and stay portable across
/// machines (no absolute paths baked in). `base_dir = path.parent()` reproduces
/// [`load_plan`] exactly.
pub fn load_plan_from(
    path: impl AsRef<Path>,
    base_dir: Option<&Path>,
) -> Result<CompiledPlan, LoaderError> {
    let path = path.as_ref();
    // `load_plan_schema_from` parses AND materializes any parametric `children:`
    // block (draft ADR 0100), so the authored plan the validator/compiler see
    // already carries the synthesized child members / expense lines / goal bindings.
    let plan = load_plan_schema_from(path, base_dir)?;
    compile::validate_flex_coverage(&plan)?;
    Ok(compile::compile_with_base(plan, base_dir)?)
}

pub struct LoadedWithDescendants {
    pub compiled: CompiledPlan,
    pub plans_by_member: std::collections::HashMap<String, schema::Plan>,
}

/// A plan loaded once for scoring / reporting: the compiled event-log pair plus
/// the schema views every `finplan` subcommand needs, from ONE parse. This is
/// the single plan-ingestion entry point for the score / goal-diff / goal-rank /
/// describe-plan CLIs — each used to re-roll its own combination of
/// `load_plan*` + `load_plan_schema*` + `desugar_housing_flex_tiers` (a real
/// drift hazard: the housing desugar is loader policy, and a consumer that
/// forgets it sees a goal stack inconsistent with the compiled plan).
pub struct LoadedPlan {
    /// The compiled event log + identity bindings. With a `template`, the
    /// household is descendant-expanded before compilation (exactly
    /// [`load_plan_with_descendants_from`]); without, it is the authored
    /// household (exactly [`load_plan_from`]).
    pub compiled: CompiledPlan,
    /// name → standalone descendant plan from the expansion. Empty when no
    /// `template` was supplied.
    pub plans_by_member: std::collections::HashMap<String, schema::Plan>,
    /// The AUTHORED plan (parametric children materialized) with the housing
    /// flex-tier desugar applied — NOT descendant-expanded. Its `goals` match
    /// `compiled.goals`; its `expenses` are the household's own lines (the view
    /// cash-buffer sizing and per-line dollar lookups read).
    pub authored: schema::Plan,
    /// [`LoadedPlan::authored`] after descendant expansion — the schema view of
    /// the same expanded household `compiled` was built from (gift extraction,
    /// preferences). Identical to `authored` when no `template` was supplied.
    pub expanded: schema::Plan,
}

/// Load a plan for scoring / reporting: one parse, one flex-coverage
/// validation, then the compiled pair plus the desugared schema views (see
/// [`LoadedPlan`]). `template = None` skips descendant expansion (the
/// goal-diff / goal-rank / describe-plan shape); `Some` expands at `depth`
/// (the score shape).
pub fn load_for_scoring(
    path: impl AsRef<Path>,
    base_dir: Option<&Path>,
    template: Option<&DescendantTemplate>,
    depth: u32,
    whole_house_edge: Option<home_cost::BandEdge>,
) -> Result<LoadedPlan, LoaderError> {
    let path = path.as_ref();
    let mut raw = load_plan_schema_from(path, base_dir)?;
    // ADR 0117 § 4: the CLI bracket flag overrides the plan's committed edge
    // BEFORE any desugar/compile — every whole-house-priced object (the
    // whole_house rent rung and the owned detached dividend) slides together.
    if let Some(edge) = whole_house_edge {
        raw.housing_whole_house_rent_edge = edge;
    }
    compile::validate_flex_coverage(&raw)?;
    // The compiled pair expands the RAW plan; `compile_with_base` applies the
    // housing desugar itself, to the expanded plan.
    let (compiled, plans_by_member) = match template {
        Some(t) => {
            let expanded = expand_descendants(raw.clone(), t, depth)?;
            (
                compile::compile_with_base(expanded.plan, base_dir)?,
                expanded.plans_by_member,
            )
        }
        None => (
            compile::compile_with_base(raw.clone(), base_dir)?,
            std::collections::HashMap::new(),
        ),
    };
    // The schema views get the SAME housing flex-tier desugar the compiler
    // applied (single-shot per plan object — applied here exactly once to the
    // freshly-parsed `raw`), so their `goals` / flexible lines stay consistent
    // with the compiled plan.
    let mut authored = raw;
    compile::desugar_housing_flex_tiers(&mut authored)?;
    let expanded = match template {
        Some(t) => expand_descendants(authored.clone(), t, depth)?.plan,
        None => authored.clone(),
    };
    Ok(LoadedPlan {
        compiled,
        plans_by_member,
        authored,
        expanded,
    })
}

pub fn load_plan_with_descendants(
    path: impl AsRef<Path>,
    template: &DescendantTemplate,
    depth: u32,
) -> Result<LoadedWithDescendants, LoaderError> {
    let path = path.as_ref();
    load_plan_with_descendants_from(path, template, depth, path.parent())
}

/// Base-dir-aware [`load_plan_with_descendants`] (see [`load_plan_from`] for why
/// `base_dir` may differ from the YAML file's own parent directory).
pub fn load_plan_with_descendants_from(
    path: impl AsRef<Path>,
    template: &DescendantTemplate,
    depth: u32,
    base_dir: Option<&Path>,
) -> Result<LoadedWithDescendants, LoaderError> {
    let path = path.as_ref();
    let raw = load_plan_schema_from(path, base_dir)?;
    compile::validate_flex_coverage(&raw)?;
    let expanded = expand_descendants(raw, template, depth)?;
    let compiled = compile::compile_with_base(expanded.plan, base_dir)?;
    Ok(LoadedWithDescendants {
        compiled,
        plans_by_member: expanded.plans_by_member,
    })
}

/// Parse plan YAML into the raw `schema::Plan` (no `EventLog`
/// compilation). v1.1.4 CLI uses this to extract `beneficiary`-tagged
/// flex items for `BeneficiaryTargets.gifts_by_donor`, since the
/// compiled `EventLog` drops the beneficiary tag.
pub fn load_plan_schema(path: impl AsRef<Path>) -> Result<schema::Plan, LoaderError> {
    let path = path.as_ref();
    load_plan_schema_from(path, path.parent())
}

/// Base-dir-aware [`load_plan_schema`] — resolves the parametric children
/// `template:` against `base_dir` (see [`load_plan_from`]).
pub fn load_plan_schema_from(
    path: impl AsRef<Path>,
    base_dir: Option<&Path>,
) -> Result<schema::Plan, LoaderError> {
    let path = path.as_ref();
    let contents = fs::read_to_string(path)?;
    let mut plan: schema::Plan = serde_yaml::from_str(&contents)?;
    retirement::validate(&plan)?;
    // Materialize the parametric `children:` block (draft ADR 0100) here, the
    // single chokepoint every load path funnels through (`load_plan`,
    // `load_plan_with_descendants`, and the CLI's schema-peek + score paths). A
    // plan with no `children:` block is untouched (no template I/O).
    children::materialize_children(&mut plan, base_dir)?;
    opening_basis::materialize(&mut plan, base_dir)?;
    Ok(plan)
}

#[cfg(test)]
mod beneficiary_extraction_tests {
    use super::*;

    #[test]
    fn absent_descendant_declaration_never_generates_auto_gifts() {
        let plan: schema::Plan = serde_yaml::from_str(
            r#"
evaluation_date: 2034-01-01
tax: proportional
members:
  - {name: adult, birth_year: 1980, sex: female}
  - {name: child, birth_year: 2010, sex: male}
income: []
expenses: {essential: [], flexible: []}
"#,
        )
        .unwrap();
        let template: crate::DescendantTemplate =
            serde_yaml::from_str("career_start_age: 22\ngift_per_donor_per_recipient_real: 1000\n")
                .unwrap();
        let expanded = crate::descendants::expand_descendants(plan, &template, 0).unwrap();
        let eval_date = expanded.plan.evaluation_date.unwrap();
        let by_donor = extract_gift_targets_by_donor(&expanded.plan, "child", eval_date, 720);
        let total: f64 = by_donor.values().flat_map(|v| v.iter()).sum();
        assert_eq!(
            total, 0.0,
            "An undeclared gift must not appear from template defaults"
        );
    }
}

#[cfg(test)]
mod flex_tiers_tests {
    use super::*;
    use crate::schema::{Expenses, Member, Plan, RecurringCashflow, SexYaml};
    use chrono::NaiveDate;

    fn eval() -> NaiveDate {
        NaiveDate::from_ymd_opt(2026, 1, 1).unwrap()
    }

    fn minimal_plan(flex_items: Vec<RecurringCashflow>) -> Plan {
        Plan {
            evaluation_date: Some(eval()),
            opening_tax_year: None,
            initial_wealth: 0.0,
            ca_net_capital_loss_carryforward: Default::default(),
            us_capital_loss_carryover: Default::default(),
            disability_insurance: Default::default(),
            hazards: Default::default(),
            tax: Default::default(),
            cash_buffer: Default::default(),
            preferences: Default::default(),
            goals: vec![],
            housing_needs: vec![],
            housing_whole_house_rent_edge: Default::default(),
            uncertainty: vec![],
            children: None,
            members: vec![Member {
                name: "primary".into(),
                birth_year: 1980,
                sex: SexYaml::Male,
                descendants: vec![],
            }],
            income: vec![],
            expenses: Expenses {
                essential: vec![],
                flexible: flex_items,
            },
            lump_sums: vec![],
            accounts: None,
            policy: None,
            descendants: vec![],
        }
    }

    fn cf(name: &str, amount_per_yr: f64, priority: u8) -> RecurringCashflow {
        RecurringCashflow {
            name: name.into(),
            member: None,
            amount_per_yr,
            start_year: Some(2026),
            end_year: 2060,
            real_growth_rate: 0.0,
            priority,
            beneficiary: None,
            tax_character: None,
            employer: None,
            currency: None,
            label: None,
            description: None,
            cadence: None,
        }
    }

    #[test]
    fn empty_flex_returns_empty_tiers() {
        let plan = minimal_plan(vec![]);
        let tiers = flex_tiers_by_month(&plan, eval(), 12);
        assert!(tiers.is_empty(), "expected empty tiers for no flex items");
    }

    #[test]
    fn single_priority_returns_one_tier() {
        let plan = minimal_plan(vec![cf("travel", 12_000.0, 0)]);
        let tiers = flex_tiers_by_month(&plan, eval(), 12);
        assert_eq!(tiers.len(), 1, "expected 1 tier");
        assert_eq!(tiers[0].len(), 12);
        for &v in &tiers[0] {
            assert!((v - 1_000.0).abs() < 1.0, "expected ~$1000/mo, got {v}");
        }
    }

    #[test]
    fn two_priorities_returns_two_tiers_highest_first() {
        let plan = minimal_plan(vec![cf("travel", 12_000.0, 0), cf("college", 24_000.0, 1)]);
        let tiers = flex_tiers_by_month(&plan, eval(), 12);
        assert_eq!(tiers.len(), 2, "expected 2 tiers");
        for &v in &tiers[0] {
            assert!(
                (v - 2_000.0).abs() < 1.0,
                "tier[0] expected ~$2000/mo (college), got {v}"
            );
        }
        for &v in &tiers[1] {
            assert!(
                (v - 1_000.0).abs() < 1.0,
                "tier[1] expected ~$1000/mo (travel), got {v}"
            );
        }
    }

    #[test]
    fn items_with_same_priority_are_summed_into_one_tier() {
        let plan = minimal_plan(vec![cf("travel_a", 6_000.0, 0), cf("travel_b", 6_000.0, 0)]);
        let tiers = flex_tiers_by_month(&plan, eval(), 12);
        assert_eq!(
            tiers.len(),
            1,
            "both priority-0 items should merge into one tier"
        );
        for &v in &tiers[0] {
            assert!(
                (v - 1_000.0).abs() < 1.0,
                "expected ~$1000/mo combined, got {v}"
            );
        }
    }

    #[test]
    fn item_outside_date_range_contributes_zero() {
        let mut item = cf("far_future", 12_000.0, 0);
        item.start_year = Some(2030);
        let plan = minimal_plan(vec![item]);
        let tiers = flex_tiers_by_month(&plan, eval(), 12);
        assert_eq!(tiers.len(), 1);
        for &v in &tiers[0] {
            assert!(
                (v - 0.0).abs() < 1e-9,
                "expected 0 before start_year, got {v}"
            );
        }
    }
}

/// Extract per-donor gift targets for a beneficiary, keyed by donor
/// name. Each donor's contribution is a per-month vector; the caller
/// resolves donor names to `MemberId` and applies mortality-capping at
/// scoring time. Replaces the v1.1.4 flat-sum extractor so per-donor
/// mortality termination on `MemberDeceased` is possible (closes
/// merrillfront-n6w).
///
/// Flex cashflow items whose `beneficiary == beneficiary_name` and
/// whose `member == Some(donor_name)` contribute to `donor_name`'s
/// vector. Items missing a `member` tag are bucketed under the empty
/// string and are NOT mortality-capped (they have no identifiable
/// donor — this preserves pre-existing semantics for hand-authored
/// gift items that omit the `member:` field).
pub fn extract_gift_targets_by_donor(
    plan: &schema::Plan,
    beneficiary_name: &str,
    eval_date: chrono::NaiveDate,
    horizon_months: u32,
) -> std::collections::HashMap<String, Vec<f64>> {
    use chrono::Datelike;
    let eval_year = eval_date.year();
    let eval_month = eval_date.month() as i32;

    let mut by_donor: std::collections::HashMap<String, Vec<f64>> =
        std::collections::HashMap::new();

    let monthly_amount = |cf: &schema::RecurringCashflow, m: u32| -> f64 {
        let cur_year = eval_year + (eval_month - 1 + m as i32) / 12;
        let start = cf.start_year.unwrap_or(i32::MIN);
        if cur_year < start || cur_year > cf.end_year {
            return 0.0;
        }
        cf.amount_per_yr / 12.0
    };

    for cf in &plan.expenses.flexible {
        if cf.beneficiary.as_deref() != Some(beneficiary_name) {
            continue;
        }
        let donor_key = cf.member.clone().unwrap_or_default();
        let entry = by_donor
            .entry(donor_key)
            .or_insert_with(|| vec![0.0; horizon_months as usize]);
        for m in 0..horizon_months {
            entry[m as usize] += monthly_amount(cf, m);
        }
    }
    by_donor
}

/// Load a child plan YAML and project its cashflows over the parent's
/// horizon. The child plan is a standalone `schema::Plan`; the primary
/// member's `name` and `birth_year` define beneficiary identity, and
/// member count (1 vs 2+) determines H-R household type.
pub fn load_child_plan(
    path: impl AsRef<Path>,
    parent_eval_date: chrono::NaiveDate,
    horizon_months: u32,
) -> Result<ChildPlanData, LoaderError> {
    let plan = load_plan_schema(path)?;
    Ok(compile::compile_child_plan(
        plan,
        parent_eval_date,
        horizon_months,
    )?)
}

/// Extract per-priority-tier monthly flex targets from a plan schema.
///
/// Groups `expenses.flexible` items by `priority: u8` (descending — highest priority first).
/// Items sharing a priority are summed into the same tier.
///
/// Returns `Vec<Vec<f64>>` where:
/// - outer index = tier (0 = highest priority)
/// - inner index = month (0 = eval_date month)
/// - value = total flex target in real USD for that tier and month
///
/// Returns an empty Vec if `expenses.flexible` is empty.
pub fn flex_tiers_by_month(
    plan: &schema::Plan,
    eval_date: chrono::NaiveDate,
    horizon_months: usize,
) -> Vec<Vec<f64>> {
    use chrono::Datelike;
    use std::collections::BTreeSet;

    let priorities: Vec<u8> = plan
        .expenses
        .flexible
        .iter()
        .map(|cf| cf.priority)
        .collect::<BTreeSet<u8>>()
        .into_iter()
        .rev()
        .collect();

    if priorities.is_empty() {
        return vec![];
    }

    let eval_year = eval_date.year();
    let eval_month = eval_date.month() as i32;

    let monthly_amount = |cf: &schema::RecurringCashflow, m: usize| -> f64 {
        let cur_year = eval_year + (eval_month - 1 + m as i32) / 12;
        let start = cf.start_year.unwrap_or(i32::MIN);
        if cur_year < start || cur_year > cf.end_year {
            return 0.0;
        }
        cf.amount_per_yr / 12.0
    };

    priorities
        .iter()
        .map(|&prio| {
            (0..horizon_months)
                .map(|m| {
                    plan.expenses
                        .flexible
                        .iter()
                        .filter(|cf| cf.priority == prio)
                        .map(|cf| monthly_amount(cf, m))
                        .sum::<f64>()
                })
                .collect::<Vec<f64>>()
        })
        .collect()
}
