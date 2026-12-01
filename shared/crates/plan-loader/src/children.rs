//! Parametric children (draft ADR 0100): the DEPENDENT-phase analogue of the
//! adult-phase descendant template ([`crate::descendants`]).
//!
//! A household declares its children once, as a `children:` block — a template
//! path plus a `cohort` of `(birth_year, sex)` entries — instead of hand-authoring
//! the per-child member, the dozen `child{i}_*` expense lines, the household
//! `descendants:` membership, and the per-child goal bindings. [`materialize_children`]
//! runs at LOAD time (before validation / compile) and expands the block into
//! exactly those hand-authored artefacts, so the rest of the pipeline never sees
//! the `children:` shorthand.
//!
//! The template is data-driven: each stream carries a `tier` (essential floor vs
//! flex premium), an age window (`start_age`/`end_age`, resolved against the
//! child's birth year exactly like [`crate::descendants`] does), an amount, a
//! real growth rate, an optional currency, and an optional tax character. Rust
//! knows nothing about specific streams — add/rename/remove them in the YAML.

use std::path::Path;

use serde::Deserialize;
use thiserror::Error;

use crate::schema::{
    CadenceYaml, Children, CurrencyYaml, DescendantDecl, GoalBinding, GoalUnitYaml, Member, Plan,
    RecurringCashflow, TaxCharacterYaml,
};

/// The dependent-phase child lifecycle template. Mirrors the shape of
/// `config/descendant_default.yaml` but with a single `streams` list whose
/// entries are tier-tagged (essential vs flexible).
#[derive(Debug, Deserialize, Clone)]
#[serde(deny_unknown_fields)]
pub struct ChildDependentTemplate {
    pub streams: Vec<ChildStream>,
}

/// One dependent-phase stream. `start_age`/`end_age` are the child's age at the
/// first/last (inclusive) plan year the stream is active; the materializer dates
/// them as `birth_year + start_age` … `birth_year + end_age`.
#[derive(Debug, Deserialize, Clone)]
#[serde(deny_unknown_fields)]
pub struct ChildStream {
    pub name: String,
    pub tier: ChildTier,
    pub amount_per_yr: f64,
    pub start_age: i32,
    pub end_age: i32,
    #[serde(default)]
    pub real_growth_rate: f64,
    /// Native settlement currency. Absent ⇒ USD (the ledger numéraire), matching
    /// the `RecurringCashflow` default.
    #[serde(default)]
    pub currency: Option<CurrencyYaml>,
    /// Optional tax character. Absent ⇒ the category default (TaxFree for an
    /// expense), exactly as the hand-authored child lines (which declared none).
    #[serde(default)]
    pub tax_character: Option<TaxCharacterYaml>,
    /// Self-describing-primitives (ADR 0101): display name, plain-language gloss,
    /// and cost cadence, mapped onto the materialized `RecurringCashflow` so the
    /// per-child lines describe themselves like every other stream.
    #[serde(default)]
    pub label: Option<String>,
    #[serde(default)]
    pub description: Option<String>,
    #[serde(default)]
    pub cadence: Option<CadenceYaml>,
}

/// Which expense pool a [`ChildStream`] joins.
#[derive(Debug, Deserialize, Clone, Copy, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum ChildTier {
    /// The must-fund age-stage floor → `expenses.essential`.
    Essential,
    /// The market-contingent premium / upgrade → `expenses.flexible`.
    Flexible,
}

#[derive(Debug, Error)]
pub enum ChildrenError {
    #[error("children.template '{path}': cannot read: {source}")]
    TemplateIo {
        path: String,
        source: std::io::Error,
    },
    #[error("children.template '{path}': parse: {source}")]
    TemplateParse {
        path: String,
        source: serde_yaml::Error,
    },
}

/// Materialize a plan's `children:` block (draft ADR 0100) in place, then clear
/// it. No-op (and no template I/O) when the plan declares no `children:` — every
/// plan that predates the block stays byte-identical.
///
/// For each cohort entry `i` (1-based), this appends a `child{i}` [`Member`]
/// (birth year + sex from the cohort entry, plus the same `descendants:
/// [{count: 2}]` the hand-authored children carried) and the template streams as
/// `child{i}_{stream}` recurring cashflows (absolute years from `birth_year +
/// start_age/end_age`) into the essential or flexible pool per the stream's tier.
/// It then adds all `child{i}` to a single household-level `descendants:`
/// membership and expands the per-child goal bindings against the cohort.
///
/// `plan_dir` resolves the (relative) template path; `None` resolves it against
/// the current working directory.
pub fn materialize_children(plan: &mut Plan, plan_dir: Option<&Path>) -> Result<(), ChildrenError> {
    let Some(children) = plan.children.take() else {
        return Ok(());
    };

    let template = load_template(&children, plan_dir)?;
    let cohort_size = children.cohort.len();

    let mut child_names: Vec<String> = Vec::with_capacity(cohort_size);
    for (idx, child) in children.cohort.iter().enumerate() {
        let i = idx + 1; // 1-based naming: child1, child2, …
        let child_name = format!("child{i}");
        child_names.push(child_name.clone());

        plan.members.push(Member {
            name: child_name.clone(),
            birth_year: child.birth_year,
            sex: child.sex,
            // Hypothetical grandkids — inert at depth 0, matching the
            // hand-authored `descendants: [{count: 2}]` each child carried.
            descendants: vec![DescendantDecl {
                count: 2,
                ..Default::default()
            }],
        });

        for stream in &template.streams {
            let cashflow = RecurringCashflow {
                name: format!("{child_name}_{}", stream.name),
                member: None, // shared household expense (no `member:`), as before
                amount_per_yr: stream.amount_per_yr,
                start_year: Some(child.birth_year + stream.start_age),
                end_year: child.birth_year + stream.end_age,
                real_growth_rate: stream.real_growth_rate,
                priority: 0,
                beneficiary: None,
                tax_character: stream.tax_character,
                employer: None,
                currency: stream.currency,
                label: stream.label.clone(),
                description: stream.description.clone(),
                cadence: stream.cadence,
            };
            match stream.tier {
                ChildTier::Essential => plan.expenses.essential.push(cashflow),
                ChildTier::Flexible => plan.expenses.flexible.push(cashflow),
            }
        }
    }

    // Classify the cohort as the household's CHILDREN (one membership decl),
    // matching the former hand-authored `descendants: - members: [child1, child2]`.
    plan.descendants.push(DescendantDecl {
        members: child_names,
        ..Default::default()
    });

    expand_goal_bindings(plan, cohort_size);

    Ok(())
}

fn load_template(
    children: &Children,
    plan_dir: Option<&Path>,
) -> Result<ChildDependentTemplate, ChildrenError> {
    let template_path = match plan_dir {
        Some(dir) => dir.join(&children.template),
        None => std::path::PathBuf::from(&children.template),
    };
    let text =
        std::fs::read_to_string(&template_path).map_err(|source| ChildrenError::TemplateIo {
            path: children.template.clone(),
            source,
        })?;
    serde_yaml::from_str(&text).map_err(|source| ChildrenError::TemplateParse {
        path: children.template.clone(),
        source,
    })
}

/// Expand every goal's per-child binding forms against the materialized cohort.
///
/// - `per_child_lines: [a, b]` → one binding whose `lines` are `child{i}_a`,
///   `child{i}_b` for every child `i` (1-based, child-major order).
/// - `per_child_claimant_line: a` → fans the binding out into one binding per
///   child (claimant `j` ⇒ `child{j+1}_a`) and DERIVES the goal's `claimants`
///   count = cohort length.
///
/// Explicit `lines:`/`claimant:` bindings (no per-child form) pass through
/// unchanged.
fn expand_goal_bindings(plan: &mut Plan, cohort_size: usize) {
    for goal in &mut plan.goals {
        let mut new_binds: Vec<GoalBinding> = Vec::new();
        let mut used_claimant_form = false;

        for bind in &goal.binds {
            if let Some(stream) = &bind.per_child_claimant_line {
                used_claimant_form = true;
                for j in 0..cohort_size {
                    new_binds.push(GoalBinding {
                        claimant: Some(j as u32),
                        lines: vec![format!("child{}_{}", j + 1, stream)],
                        ..Default::default()
                    });
                }
            } else if !bind.per_child_lines.is_empty() {
                let mut lines = Vec::with_capacity(cohort_size * bind.per_child_lines.len());
                for i in 1..=cohort_size {
                    for stream in &bind.per_child_lines {
                        lines.push(format!("child{i}_{stream}"));
                    }
                }
                new_binds.push(GoalBinding {
                    claimant: bind.claimant,
                    lines,
                    ..Default::default()
                });
            } else {
                new_binds.push(bind.clone());
            }
        }

        goal.binds = new_binds;

        // A claimant-split goal's `claimants` count is derived from the cohort.
        if used_claimant_form {
            if let GoalUnitYaml::FractionOfClaimantsCleared { claimants, .. } = &mut goal.unit {
                *claimants = cohort_size as u32;
            }
        }
    }
}
