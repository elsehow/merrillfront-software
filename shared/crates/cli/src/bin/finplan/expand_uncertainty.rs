//! `finplan expand-uncertainty` — ADR 0099 expander.
//!
//! Materializes a household plan's declared `uncertainty:` space into concrete,
//! single-valued plan **instances** (the cross-product base × {alternatives}),
//! plus an `ensemble.json` mapping each instance label to its facet overrides and
//! file path. This is the input the `robust-equity` reducer (and the box scorer)
//! consume — it REPLACES hand-authored sibling configs: one base plan + the block
//! generates every corner, including ones nobody wrote (e.g. the partner-only
//! retirement corner).
//!
//! Port of `tools/bo/studies/2026-06-26-rent-vs-buy-3scenario/expand_uncertainty.py`
//! (the ADR 0099 PoC). Handles **scalar** facets (an income line's field) and
//! **structural** facets — a `children.cohort` target whose base/alternatives are
//! whole cohort lists, so family size is a priced fork like the retirement dates
//! (ADR 0099 amendment; resolves the v1 scalar-only deferral). A structural
//! alternative replaces the `children.cohort` sequence wholesale, and the loader
//! re-materializes the dependent-phase template per cohort entry downstream.
//!
//! Instances are throwaway scoring inputs: the `uncertainty:` block is stripped
//! (each instance is resolved) and YAML comments are not preserved — they live
//! only in the canonical plan.

use anyhow::{Context, Result, bail};
use clap::Args;
use plan_loader::schema::UncertaintyFacet;
use serde_yaml::Value;
use std::path::PathBuf;

#[derive(Args)]
pub struct ExpandUncertaintyArgs {
    /// Path to the base plan YAML (carries the `uncertainty:` block).
    pub plan: PathBuf,
    /// Output directory for the instance YAMLs + `ensemble.json`.
    #[arg(long)]
    pub out: PathBuf,
}

/// One materialized corner of the uncertainty cross-product.
#[derive(Debug)]
struct Instance {
    /// Facets at their non-base value joined by `+` (`baseline` if all base).
    label: String,
    /// `facet name -> chosen value` for this corner (the marginalization key map).
    overrides: serde_yaml::Mapping,
    /// The resolved, single-valued plan (uncertainty block stripped).
    plan: Value,
}

pub fn run(args: ExpandUncertaintyArgs) -> Result<()> {
    let text = std::fs::read_to_string(&args.plan)
        .with_context(|| format!("reading plan {}", args.plan.display()))?;
    let plan: Value = serde_yaml::from_str(&text)
        .with_context(|| format!("parsing plan {}", args.plan.display()))?;

    // Relative file refs (children `template:`, `lots_file:`) are left UNTOUCHED:
    // instances stay portable, and the scorer resolves them against the source
    // plan's directory via `finplan score --base <source-plan-dir>` (ADR 0099).
    let ensemble = enumerate_ensemble(&plan)?;

    std::fs::create_dir_all(&args.out)
        .with_context(|| format!("creating out dir {}", args.out.display()))?;

    let base_abs = std::fs::canonicalize(&args.plan).unwrap_or_else(|_| args.plan.clone());
    let mut manifest_instances = Vec::new();
    for inst in &ensemble {
        let path = args.out.join(format!("{}.yaml", inst.label));
        let yaml = serde_yaml::to_string(&inst.plan)?;
        std::fs::write(&path, yaml)
            .with_context(|| format!("writing instance {}", path.display()))?;
        let abs = std::fs::canonicalize(&path).unwrap_or(path);
        manifest_instances.push(serde_json::json!({
            "label": inst.label,
            "overrides": yaml_map_to_json(&inst.overrides),
            // The generic {axisKey: value-id} facet map the data-driven viewer
            // selects/renders on (ADR 0113) — a scalar override stays itself, a
            // structural (cohort list) override reduces to its length.
            "facets": instance_facets(inst),
            "config": abs.display().to_string(),
        }));
    }

    let manifest = serde_json::json!({
        "base_plan": base_abs.display().to_string(),
        // The Plan-Viewer facet MANIFEST (ADR 0113): one entry per viewer axis
        // (each `uncertainty:` facet + the implicit `housing` axis), with display
        // labels + base + affects_estar, read from the plan's `plan_view_axes:`.
        "axes": build_axes(&plan, &ensemble),
        "instances": manifest_instances,
    });
    let manifest_path = args.out.join("ensemble.json");
    std::fs::write(&manifest_path, serde_json::to_string_pretty(&manifest)?)
        .with_context(|| format!("writing {}", manifest_path.display()))?;

    println!(
        "expanded {} instances from {}:",
        ensemble.len(),
        args.plan.display()
    );
    for inst in &ensemble {
        println!(
            "  {:34} {}",
            inst.label,
            serde_json::to_string(&yaml_map_to_json(&inst.overrides))?
        );
    }
    println!("-> {}", manifest_path.display());
    Ok(())
}

/// Corner-label → its `{facet: value-id}` map (ADR 0113).
pub(crate) type CornerFacets =
    std::collections::BTreeMap<String, serde_json::Map<String, serde_json::Value>>;

/// The Plan-Viewer facet manifest + per-corner `{facet: value-id}` maps for a base
/// plan (ADR 0113) — the shared data-driven facet space. `expand-uncertainty` bakes
/// it into `ensemble.json`; `robust-equity` uses it to key the E\* table + hold
/// work-plan. Facet-map keys are corner labels (`baseline`, `primary_retirement`, …).
pub(crate) fn axes_and_facets(plan: &Value) -> Result<(serde_json::Value, CornerFacets)> {
    let ens = enumerate_ensemble(plan)?;
    let axes = build_axes(plan, &ens);
    let facets = ens
        .iter()
        .map(|i| (i.label.clone(), instance_facets(i)))
        .collect();
    Ok((axes, facets))
}

/// Enumerate base × {alternatives} into resolved plan instances. With no
/// `uncertainty:` block the ensemble is the single `baseline` instance (the plan
/// itself, unchanged).
fn enumerate_ensemble(plan: &Value) -> Result<Vec<Instance>> {
    let facets: Vec<UncertaintyFacet> = match plan.get("uncertainty") {
        Some(u) => serde_yaml::from_value(u.clone()).context("parsing the `uncertainty:` block")?,
        None => Vec::new(),
    };
    if facets.is_empty() {
        let mut p = plan.clone();
        strip_uncertainty(&mut p);
        return Ok(vec![Instance {
            label: "baseline".to_string(),
            overrides: serde_yaml::Mapping::new(),
            plan: p,
        }]);
    }

    // candidate values per facet = [base-from-field] + alternatives
    let mut grids: Vec<Vec<Value>> = Vec::with_capacity(facets.len());
    for f in &facets {
        let base = read_target(plan, f)
            .with_context(|| format!("reading base value for facet `{}`", f.facet))?;
        let mut grid = vec![base];
        grid.extend(f.alternatives.iter().cloned());
        grids.push(grid);
    }

    let mut out = Vec::new();
    for combo in cartesian(&grids) {
        let mut inst = plan.clone();
        strip_uncertainty(&mut inst);
        let mut overrides = serde_yaml::Mapping::new();
        let mut alt_tags = Vec::new();
        for (i, f) in facets.iter().enumerate() {
            let v = &combo[i];
            write_target(&mut inst, f, v)?;
            overrides.insert(Value::from(f.facet.clone()), v.clone());
            if *v != grids[i][0] {
                // A facet with a single alternative is identified by its name
                // alone (binary base-vs-alt — preserves the scalar label parity).
                // With multiple alternatives the name is ambiguous, so tag it with
                // a per-value discriminator (`family_size=3`): the cohort length
                // for a structural facet, the scalar value otherwise.
                let tag = if f.alternatives.len() > 1 {
                    format!("{}={}", f.facet, alt_discriminator(f, v))
                } else {
                    f.facet.clone()
                };
                alt_tags.push(tag);
            }
        }
        let label = if alt_tags.is_empty() {
            "baseline".to_string()
        } else {
            alt_tags.join("+")
        };
        out.push(Instance {
            label,
            overrides,
            plan: inst,
        });
    }
    Ok(out)
}

/// Cartesian product with the **rightmost facet varying fastest** — matches
/// Python's `itertools.product(*grids)`, so instance/label order is parity-stable.
fn cartesian(grids: &[Vec<Value>]) -> Vec<Vec<Value>> {
    let mut out: Vec<Vec<Value>> = vec![vec![]];
    for grid in grids {
        let mut next = Vec::with_capacity(out.len() * grid.len());
        for prefix in &out {
            for v in grid {
                let mut p = prefix.clone();
                p.push(v.clone());
                next.push(p);
            }
        }
        out = next;
    }
    out
}

fn strip_uncertainty(plan: &mut Value) {
    if let Value::Mapping(m) = plan {
        m.remove(Value::from("uncertainty"));
    }
}

/// Read a facet's base value off the target. A scalar facet reads one income
/// line's field; a structural (`children.cohort`) facet reads the whole cohort
/// sequence, so the base instance keeps the plan's declared cohort.
fn read_target(plan: &Value, f: &UncertaintyFacet) -> Result<Value> {
    if let Some(field) = f.target.children.as_deref() {
        return plan
            .get("children")
            .and_then(|c| c.get(field))
            .cloned()
            .with_context(|| {
                format!(
                    "facet `{}`: plan has no `children.{field}` to read the base cohort from",
                    f.facet
                )
            });
    }
    let (income, field) = scalar_target(f)?;
    find_income_field(plan, income, field)
        .with_context(|| format!("income line `{income}` field `{field}` not found"))
}

/// Set a facet's target on a (resolved) instance. A scalar facet sets one income
/// line's field; a structural (`children.cohort`) facet replaces the cohort
/// sequence wholesale (the loader re-materializes the template per entry).
fn write_target(plan: &mut Value, f: &UncertaintyFacet, val: &Value) -> Result<()> {
    if let Some(field) = f.target.children.as_deref() {
        let children = plan
            .get_mut("children")
            .and_then(|c| c.as_mapping_mut())
            .with_context(|| {
                format!(
                    "facet `{}`: plan has no `children:` block to set `children.{field}`",
                    f.facet
                )
            })?;
        children.insert(Value::from(field), val.clone());
        return Ok(());
    }
    let (income, field) = scalar_target(f)?;
    if set_income_field(plan, income, field, val) {
        Ok(())
    } else {
        bail!("income line `{income}` not found while setting field `{field}`")
    }
}

/// A per-value discriminator for labeling a multi-alternative facet's corner: the
/// cohort length (child count) for a structural facet, the scalar value otherwise.
fn alt_discriminator(f: &UncertaintyFacet, v: &Value) -> String {
    if f.target.children.is_some() {
        return v
            .as_sequence()
            .map(|s| s.len().to_string())
            .unwrap_or_else(|| "?".to_string());
    }
    match v {
        Value::Number(n) => n.to_string(),
        Value::String(s) => s.clone(),
        Value::Bool(b) => b.to_string(),
        other => serde_yaml::to_string(other)
            .unwrap_or_default()
            .trim()
            .to_string(),
    }
}

fn scalar_target(f: &UncertaintyFacet) -> Result<(&str, &str)> {
    let income = f
        .target
        .income
        .as_deref()
        .with_context(|| format!("facet `{}` target missing `income`", f.facet))?;
    let field = f
        .target
        .field
        .as_deref()
        .with_context(|| format!("facet `{}` target missing `field`", f.facet))?;
    Ok((income, field))
}

/// `true` if `m` is an income line (a mapping with both `name` and
/// `amount_per_yr`) whose `name` equals `name`.
fn is_income_line(m: &serde_yaml::Mapping, name: &str) -> bool {
    m.get(Value::from("name")).and_then(|n| n.as_str()) == Some(name)
        && m.contains_key(Value::from("amount_per_yr"))
}

fn find_income_field(v: &Value, name: &str, field: &str) -> Option<Value> {
    match v {
        Value::Mapping(m) => {
            if is_income_line(m, name) {
                return m.get(Value::from(field)).cloned();
            }
            m.values()
                .find_map(|val| find_income_field(val, name, field))
        }
        Value::Sequence(s) => s
            .iter()
            .find_map(|item| find_income_field(item, name, field)),
        _ => None,
    }
}

fn set_income_field(v: &mut Value, name: &str, field: &str, newval: &Value) -> bool {
    match v {
        Value::Mapping(m) => {
            if is_income_line(m, name) {
                m.insert(Value::from(field), newval.clone());
                return true;
            }
            m.values_mut()
                .any(|val| set_income_field(val, name, field, newval))
        }
        Value::Sequence(s) => s
            .iter_mut()
            .any(|item| set_income_field(item, name, field, newval)),
        _ => false,
    }
}

/// Convert a YAML mapping of facet overrides to a JSON object (scalars map 1:1).
fn yaml_map_to_json(m: &serde_yaml::Mapping) -> serde_json::Value {
    let mut obj = serde_json::Map::new();
    for (k, v) in m {
        let key = k.as_str().unwrap_or("").to_string();
        obj.insert(
            key,
            serde_json::to_value(v).unwrap_or(serde_json::Value::Null),
        );
    }
    serde_json::Value::Object(obj)
}

const HOUSING_AXIS: &str = "housing";

/// The viewer VALUE-ID for a facet's resolved value (ADR 0113): a **structural**
/// facet (a cohort list) reduces to its LENGTH (child count); a scalar facet keeps
/// its value. The rule keys off the wire type, so it names no facet.
fn value_id(v: &Value) -> serde_json::Value {
    match v {
        Value::Sequence(s) => serde_json::Value::from(s.len()),
        other => serde_json::to_value(other).unwrap_or(serde_json::Value::Null),
    }
}

/// Canonical string form of a value-id — matches the web's `String(v)` and
/// Python's `str(v)`, so the manifest, the E\* selection key, and corner selection
/// all compare facet values the same way across languages (ADR 0113).
fn vid_str(v: &serde_json::Value) -> String {
    match v {
        serde_json::Value::String(s) => s.clone(),
        other => other.to_string(),
    }
}

/// One ensemble instance's `{facet: value-id}` map (housing added downstream per
/// buy/rent — it is not an `uncertainty:` facet).
fn instance_facets(inst: &Instance) -> serde_json::Map<String, serde_json::Value> {
    let mut m = serde_json::Map::new();
    for (k, v) in &inst.overrides {
        if let Some(key) = k.as_str() {
            m.insert(key.to_string(), value_id(v));
        }
    }
    m
}

/// Build the Plan-Viewer axes manifest from the plan's `plan_view_axes:` block +
/// the enumerated ensemble (ADR 0113). One entry per declared axis: display label,
/// the plan-of-record `base` value (the `baseline` corner's), `affects_estar`, and
/// the value set (declaration order, filtered to values actually in the ensemble;
/// housing keeps all declared since it is swept downstream, not in `overrides`).
fn build_axes(plan: &Value, ensemble: &[Instance]) -> serde_json::Value {
    use std::collections::{HashMap, HashSet};

    let decls = plan
        .get("plan_view_axes")
        .and_then(|v| v.as_sequence())
        .cloned()
        .unwrap_or_default();

    // facet -> set of value-id string forms actually present across the ensemble
    let mut present: HashMap<String, HashSet<String>> = HashMap::new();
    for inst in ensemble {
        for (k, v) in &inst.overrides {
            if let Some(key) = k.as_str() {
                present
                    .entry(key.to_string())
                    .or_default()
                    .insert(vid_str(&value_id(v)));
            }
        }
    }
    let base_facets = ensemble
        .iter()
        .find(|i| i.label == "baseline")
        .map(instance_facets)
        .unwrap_or_default();

    let mut axes = Vec::new();
    for d in &decls {
        let key = d
            .get("facet")
            .and_then(|v| v.as_str())
            .unwrap_or("")
            .to_string();
        let label = d
            .get("label")
            .and_then(|v| v.as_str())
            .unwrap_or(&key)
            .to_string();
        let affects = d
            .get("affects_estar")
            .and_then(|v| v.as_bool())
            .unwrap_or(false);

        // declared (value-id, label) pairs in config order
        let mut declared: Vec<(serde_json::Value, String)> = Vec::new();
        if let Some(vm) = d.get("values").and_then(|v| v.as_mapping()) {
            for (vk, vl) in vm {
                let id = value_id(vk);
                let lbl = vl
                    .as_str()
                    .map(|s| s.to_string())
                    .unwrap_or_else(|| vid_str(&id));
                declared.push((id, lbl));
            }
        }

        let pset = present.get(&key);
        let is_housing = key == HOUSING_AXIS;
        let mut values = Vec::new();
        let mut seen: HashSet<String> = HashSet::new();
        for (id, lbl) in &declared {
            let sid = vid_str(id);
            if is_housing || pset.is_some_and(|p| p.contains(&sid)) {
                values.push(serde_json::json!({ "id": id, "label": lbl }));
                seen.insert(sid);
            }
        }
        // any present value the config forgot to label → append (fallback label)
        if let Some(p) = pset {
            let mut extra: Vec<&String> = p.iter().filter(|s| !seen.contains(*s)).collect();
            extra.sort();
            for s in extra {
                values.push(serde_json::json!({ "id": s, "label": s }));
            }
        }

        let base = if is_housing {
            serde_json::Value::from("buy")
        } else {
            base_facets.get(&key).cloned().unwrap_or_else(|| {
                values
                    .first()
                    .and_then(|v| v.get("id").cloned())
                    .unwrap_or(serde_json::Value::Null)
            })
        };

        let mut ax = serde_json::Map::new();
        ax.insert("key".into(), serde_json::json!(key));
        ax.insert("label".into(), serde_json::json!(label));
        ax.insert("base".into(), base);
        if affects {
            ax.insert("affects_estar".into(), serde_json::json!(true));
        }
        ax.insert("values".into(), serde_json::Value::Array(values));
        axes.push(serde_json::Value::Object(ax));
    }
    serde_json::Value::Array(axes)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A minimal synthetic plan with two income lines and a two-facet scalar
    /// uncertainty block — exercises the expander without touching real config
    /// (ADR 0078: math/structure tests on synthetic inputs only).
    fn synthetic_plan() -> Value {
        serde_yaml::from_str(
            r#"
income:
  - name: primary_salary
    amount_per_yr: 48000
    end_year: 2055
  - name: partner_salary
    amount_per_yr: 62000
    end_year: 2055
uncertainty:
  - facet: primary_retirement
    target: { income: primary_salary, field: end_year }
    alternatives: [2035]
  - facet: partner_retirement
    target: { income: partner_salary, field: end_year }
    alternatives: [2035]
"#,
        )
        .unwrap()
    }

    fn labels(ensemble: &[Instance]) -> Vec<String> {
        ensemble.iter().map(|i| i.label.clone()).collect()
    }

    #[test]
    fn no_uncertainty_block_yields_single_baseline() {
        let plan: Value =
            serde_yaml::from_str("income:\n  - name: x\n    amount_per_yr: 1\n").unwrap();
        let ens = enumerate_ensemble(&plan).unwrap();
        assert_eq!(labels(&ens), vec!["baseline"]);
        assert!(ens[0].plan.get("uncertainty").is_none());
    }

    #[test]
    fn two_facets_enumerate_four_corners_in_product_order() {
        let ens = enumerate_ensemble(&synthetic_plan()).unwrap();
        // rightmost (partner) varies fastest — matches itertools.product
        assert_eq!(
            labels(&ens),
            vec![
                "baseline",
                "partner_retirement",
                "primary_retirement",
                "primary_retirement+partner_retirement",
            ]
        );
    }

    #[test]
    fn instances_strip_the_uncertainty_block() {
        let ens = enumerate_ensemble(&synthetic_plan()).unwrap();
        for inst in &ens {
            assert!(
                inst.plan.get("uncertainty").is_none(),
                "{} kept the block",
                inst.label
            );
        }
    }

    #[test]
    fn corners_set_the_target_field_to_the_chosen_value() {
        let ens = enumerate_ensemble(&synthetic_plan()).unwrap();
        let get =
            |inst: &Instance, who: &str| find_income_field(&inst.plan, who, "end_year").unwrap();

        let baseline = ens.iter().find(|i| i.label == "baseline").unwrap();
        assert_eq!(get(baseline, "primary_salary"), Value::from(2055));
        assert_eq!(get(baseline, "partner_salary"), Value::from(2055));

        let both = ens
            .iter()
            .find(|i| i.label == "primary_retirement+partner_retirement")
            .unwrap();
        assert_eq!(get(both, "primary_salary"), Value::from(2035));
        assert_eq!(get(both, "partner_salary"), Value::from(2035));

        let primary = ens
            .iter()
            .find(|i| i.label == "primary_retirement")
            .unwrap();
        assert_eq!(get(primary, "primary_salary"), Value::from(2035));
        assert_eq!(
            get(primary, "partner_salary"),
            Value::from(2055),
            "only primary's line moves"
        );
    }

    #[test]
    fn overrides_record_every_facet_value() {
        let ens = enumerate_ensemble(&synthetic_plan()).unwrap();
        let primary = ens
            .iter()
            .find(|i| i.label == "primary_retirement")
            .unwrap();
        assert_eq!(
            primary.overrides.get(Value::from("primary_retirement")),
            Some(&Value::from(2035))
        );
        assert_eq!(
            primary.overrides.get(Value::from("partner_retirement")),
            Some(&Value::from(2055))
        );
    }

    /// A synthetic plan with a structural `children.cohort` facet spanning three
    /// family sizes (base 2, alternatives 1 and 3) — exercises structural
    /// expansion + multi-alternative labeling without real config (ADR 0078).
    fn structural_plan() -> Value {
        serde_yaml::from_str(
            r#"
children:
  template: t.yaml
  cohort:
    - { birth_year: 2031, sex: male }
    - { birth_year: 2028, sex: female }
uncertainty:
  - facet: family_size
    target: { children: cohort }
    alternatives:
      - [ { birth_year: 2031, sex: male } ]
      - [ { birth_year: 2031, sex: male }, { birth_year: 2028, sex: female }, { birth_year: 2035, sex: male } ]
"#,
        )
        .unwrap()
    }

    #[test]
    fn structural_facet_expands_over_cohorts() {
        let ens = enumerate_ensemble(&structural_plan()).unwrap();
        // base (2) + two alternatives (1, 3). A multi-alternative facet's corners
        // are disambiguated by cohort length: `family_size=1`, `family_size=3`.
        assert_eq!(
            labels(&ens),
            vec!["baseline", "family_size=1", "family_size=3"]
        );
    }

    #[test]
    fn structural_corners_replace_the_cohort_and_strip_the_block() {
        let ens = enumerate_ensemble(&structural_plan()).unwrap();
        let cohort_len = |inst: &Instance| {
            inst.plan
                .get("children")
                .and_then(|c| c.get("cohort"))
                .and_then(|c| c.as_sequence())
                .map(|s| s.len())
                .unwrap()
        };
        for inst in &ens {
            assert!(
                inst.plan.get("uncertainty").is_none(),
                "{} kept the block",
                inst.label
            );
        }
        assert_eq!(
            cohort_len(ens.iter().find(|i| i.label == "baseline").unwrap()),
            2
        );
        assert_eq!(
            cohort_len(ens.iter().find(|i| i.label == "family_size=1").unwrap()),
            1
        );
        assert_eq!(
            cohort_len(ens.iter().find(|i| i.label == "family_size=3").unwrap()),
            3
        );
    }

    #[test]
    fn structural_and_scalar_facets_cross_product() {
        // One scalar (1 alt) + one structural (2 alts) ⇒ 2 × 3 = 6 corners, with
        // the scalar tagged by name and the structural tagged by cohort length.
        let mut plan = structural_plan();
        let income: Value = serde_yaml::from_str(
            "- name: primary_salary\n  amount_per_yr: 48000\n  end_year: 2055\n",
        )
        .unwrap();
        plan.as_mapping_mut()
            .unwrap()
            .insert(Value::from("income"), income);
        if let Some(Value::Sequence(facets)) = plan.get_mut("uncertainty") {
            facets.insert(
                0,
                serde_yaml::from_str(
                    "facet: primary_retirement\ntarget: { income: primary_salary, field: end_year }\nalternatives: [2035]\n",
                )
                .unwrap(),
            );
        }
        let ens = enumerate_ensemble(&plan).unwrap();
        assert_eq!(ens.len(), 6, "2 primary × 3 family_size");
        // structural varies fastest (rightmost): each primary value pairs with all 3.
        assert_eq!(
            labels(&ens),
            vec![
                "baseline",
                "family_size=1",
                "family_size=3",
                "primary_retirement",
                "primary_retirement+family_size=1",
                "primary_retirement+family_size=3",
            ]
        );
    }

    // ---- facet manifest (ADR 0113) ----

    /// A synthetic plan carrying a scalar (affects_estar) facet, a structural
    /// facet, AND a `plan_view_axes:` display block + the implicit housing axis.
    fn plan_with_axes() -> Value {
        serde_yaml::from_str(
            r#"
income:
  - name: primary_salary
    amount_per_yr: 48000
    end_year: 2055
children:
  template: t.yaml
  cohort:
    - { birth_year: 2031, sex: male }
    - { birth_year: 2028, sex: female }
uncertainty:
  - facet: primary_retirement
    target: { income: primary_salary, field: end_year }
    alternatives: [2031]
  - facet: family_size
    target: { children: cohort }
    alternatives:
      - [ { birth_year: 2031, sex: male } ]
      - [ { birth_year: 2031, sex: male }, { birth_year: 2028, sex: female }, { birth_year: 2035, sex: male } ]
plan_view_axes:
  - facet: primary_retirement
    label: "Primary retires"
    affects_estar: true
    values: { 2055: "’55", 2031: "’31" }
  - facet: family_size
    label: "Children"
    values: { 1: "1", 2: "2", 3: "3" }
  - facet: housing
    label: "Home"
    values: { buy: "buy", rent: "rent" }
"#,
        )
        .unwrap()
    }

    #[test]
    fn instance_facets_reduce_structural_to_count_and_keep_scalars() {
        let ens = enumerate_ensemble(&plan_with_axes()).unwrap();
        let facets = |label: &str| instance_facets(ens.iter().find(|i| i.label == label).unwrap());
        assert_eq!(
            facets("baseline")["primary_retirement"],
            serde_json::json!(2055)
        );
        assert_eq!(facets("baseline")["family_size"], serde_json::json!(2)); // cohort len
        assert_eq!(facets("family_size=3")["family_size"], serde_json::json!(3));
        assert_eq!(
            facets("primary_retirement")["primary_retirement"],
            serde_json::json!(2031)
        );
    }

    #[test]
    fn build_axes_carries_labels_base_affects_estar_and_present_values() {
        let plan = plan_with_axes();
        let ens = enumerate_ensemble(&plan).unwrap();
        let axes = build_axes(&plan, &ens);
        let axes = axes.as_array().unwrap();
        assert_eq!(axes.len(), 3);

        let primary = &axes[0];
        assert_eq!(primary["key"], serde_json::json!("primary_retirement"));
        assert_eq!(primary["label"], serde_json::json!("Primary retires"));
        assert_eq!(primary["base"], serde_json::json!(2055));
        assert_eq!(primary["affects_estar"], serde_json::json!(true));
        assert_eq!(
            primary["values"],
            serde_json::json!([{"id":2055,"label":"’55"},{"id":2031,"label":"’31"}])
        );

        let family = &axes[1];
        assert_eq!(family["base"], serde_json::json!(2)); // NOT the first listed value
        assert!(family.get("affects_estar").is_none());
        assert_eq!(
            family["values"],
            serde_json::json!([{"id":1,"label":"1"},{"id":2,"label":"2"},{"id":3,"label":"3"}])
        );

        let housing = &axes[2];
        assert_eq!(housing["base"], serde_json::json!("buy"));
        assert_eq!(
            housing["values"],
            serde_json::json!([{"id":"buy","label":"buy"},{"id":"rent","label":"rent"}])
        );
    }

    #[test]
    fn build_axes_drops_declared_values_absent_from_the_ensemble() {
        // Same axes, but the ensemble only offers family {2,3} (drop the 1-child alt).
        let mut plan = plan_with_axes();
        if let Some(Value::Sequence(facets)) = plan.get_mut("uncertainty") {
            // family_size is the 2nd facet; keep only the three-child alternative.
            if let Some(fam) = facets.get_mut(1).and_then(|f| f.as_mapping_mut()) {
                let three: Value = serde_yaml::from_str(
                    "- [ { birth_year: 2031, sex: male }, { birth_year: 2028, sex: female }, { birth_year: 2035, sex: male } ]",
                )
                .unwrap();
                fam.insert(Value::from("alternatives"), three);
            }
        }
        let ens = enumerate_ensemble(&plan).unwrap();
        let axes = build_axes(&plan, &ens);
        let family = &axes.as_array().unwrap()[1];
        // config declares 1/2/3 but the ensemble only has 2 (base) + 3 → 1 dropped.
        assert_eq!(
            family["values"],
            serde_json::json!([{"id":2,"label":"2"},{"id":3,"label":"3"}])
        );
    }
}
