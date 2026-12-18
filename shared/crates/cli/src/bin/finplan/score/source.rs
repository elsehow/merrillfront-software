//! Loading of a plan source (YAML, lifecycle template, housing band) shared by
//! `pretrade` and `describe-plan`.

use std::path::{Path, PathBuf};

use anyhow::Context;
use plan_loader::load_plan_schema_from;

pub(crate) fn load_conditional_source_with_options(
    path: &Path,
    lifecycle_template: Option<&Path>,
    descendant_depth: u32,
    housing_whole_house_rent: Option<&str>,
) -> anyhow::Result<plan_loader::LoadedPlan> {
    load_conditional_source_with_base(
        path,
        path.parent(),
        lifecycle_template,
        descendant_depth,
        housing_whole_house_rent,
    )
}

pub(crate) fn load_conditional_source_with_base(
    path: &Path,
    base: Option<&Path>,
    lifecycle_template: Option<&Path>,
    descendant_depth: u32,
    housing_whole_house_rent: Option<&str>,
) -> anyhow::Result<plan_loader::LoadedPlan> {
    let template = resolve_source_template(path, base, lifecycle_template, descendant_depth)?;
    let edge = housing_whole_house_rent
        .map(str::parse::<home_cost::BandEdge>)
        .transpose()
        .map_err(|e| anyhow::anyhow!("invalid housing band: {e}"))?;
    Ok(plan_loader::load_for_scoring(
        path,
        base,
        Some(&template),
        descendant_depth,
        edge,
    )?)
}

pub(crate) fn source_template_path(
    base: Option<&Path>,
    lifecycle_template: Option<&Path>,
) -> PathBuf {
    lifecycle_template
        .map(Path::to_path_buf)
        .unwrap_or_else(|| {
            base.unwrap_or_else(|| Path::new("."))
                .join("descendant_default.yaml")
        })
}

/// Resolve an explicit lifecycle template, or the plan's own sibling template.
/// A template-free plan at depth zero uses the inert default. Never search an
/// unrelated working directory for a household lifecycle.
fn resolve_source_template(
    path: &Path,
    base: Option<&Path>,
    lifecycle_template: Option<&Path>,
    descendant_depth: u32,
) -> anyhow::Result<plan_loader::DescendantTemplate> {
    let template_path = source_template_path(base, lifecycle_template);
    if template_path.exists() {
        let text = std::fs::read_to_string(&template_path)
            .with_context(|| format!("reading template {}", template_path.display()))?;
        return serde_yaml::from_str(&text)
            .with_context(|| format!("parsing template {}", template_path.display()));
    }
    anyhow::ensure!(
        lifecycle_template.is_none(),
        "explicit lifecycle template is missing: {}",
        template_path.display()
    );
    // Peek at the plan to decide whether the template is load-bearing.
    let peek = load_plan_schema_from(path, base).with_context(|| {
        format!(
            "reading plan schema {} (for template-need check)",
            path.display()
        )
    })?;
    let plan_has_descendants =
        !peek.descendants.is_empty() || peek.members.iter().any(|m| !m.descendants.is_empty());
    if descendant_depth > 0 || plan_has_descendants {
        anyhow::bail!(
            "lifecycle template not found at {} (provide --lifecycle_template or a sibling-of-plan template); \
             plan declares descendants or --descendant_depth={} > 0, so a template is required",
            template_path.display(),
            descendant_depth
        );
    }
    Ok(inert_template())
}

/// Inert lifecycle template: zero materializations, default scalars.
/// Returned by the template lookup when the plan declares no
/// descendants and `--descendant_depth=0` — `expand_descendants` walks
/// the empty `descendants:` vecs and does nothing, so this template's
/// contents are never read. Avoids requiring a YAML file callers
/// don't actually use.
fn inert_template() -> plan_loader::DescendantTemplate {
    plan_loader::DescendantTemplate {
        career_start_age: 23,
        income_streams: vec![],
        essential_streams: vec![],
        flexible_streams: vec![],
        num_kids: 0,
        kids_birth_age_first: 30,
        kids_birth_gap_years: 3,
        gift_per_donor_per_recipient_real: 19000.0,
        has_partner: false,
    }
}
