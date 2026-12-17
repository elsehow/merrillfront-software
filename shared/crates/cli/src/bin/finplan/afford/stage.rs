//! Prepare a no-gift sweep. Check the entire ensemble before replacing any file.
use anyhow::{Context, Result, ensure};
use clap::Args;
use serde_yaml::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Write;
use std::path::{Component, Path, PathBuf};

#[derive(Args)]
pub struct StageArgs {
    /// Generated plans beside ensemble.json.
    corners: PathBuf,
    /// Original plan relative to which templates and lot files resolve.
    base_plan: PathBuf,
}

fn collect<'a>(node: &'a Value, refs: &mut BTreeMap<&'a str, bool>) {
    match node {
        Value::Mapping(m) => {
            for (k, v) in m {
                match (k.as_str(), v.as_str()) {
                    (
                        Some(key @ ("template" | "lots_file" | "opening_basis_file" | "lifecycle")),
                        Some(rel),
                    ) => {
                        *refs.entry(rel).or_default() |= key == "template";
                    }
                    _ => collect(v, refs),
                }
            }
        }
        Value::Sequence(items) => {
            for v in items {
                collect(v, refs);
            }
        }
        _ => {}
    }
}

fn relative(name: &str) -> Result<PathBuf> {
    let path = Path::new(name);
    ensure!(
        !name.contains('\\')
            && !path.is_absolute()
            && path
                .components()
                .all(|c| matches!(c, Component::Normal(_) | Component::CurDir)),
        "asset or label escapes its directory: {name}"
    );
    let rel: PathBuf = path
        .components()
        .filter(|x| *x != Component::CurDir)
        .collect();
    ensure!(!rel.as_os_str().is_empty(), "empty asset path");
    Ok(rel)
}

fn without_gifts(bytes: &[u8], template: bool) -> Result<Vec<u8>> {
    let mut doc: Value = serde_yaml::from_slice(bytes)?;
    let (field, expected) = if template {
        ("name", ["gift_base_premium", "gift_stretch_premium"])
    } else {
        ("id", ["child_gift_base", "child_gift_stretch"])
    };
    let mut missing = BTreeSet::from(expected);
    for (key, value) in doc.as_mapping_mut().context("expected YAML mapping")? {
        if !template && key.as_str() != Some("goals") {
            continue;
        }
        if let Some(items) = value.as_sequence_mut() {
            items.retain(|v| {
                if let Some(name) = v[field].as_str().filter(|name| expected.contains(name)) {
                    missing.remove(name);
                    return false;
                }
                true
            });
        }
    }
    ensure!(
        missing.is_empty(),
        "missing scheduled gift entries {missing:?}"
    );
    let serialized = serde_yaml::to_string(&doc)?;
    ensure!(
        serde_yaml::from_str::<Value>(&serialized)? == doc,
        "YAML round trip changed the plan"
    );
    Ok(serialized.into_bytes())
}

pub fn run(args: StageArgs) -> Result<()> {
    let root = args.corners.canonicalize()?;
    let base = args.base_plan.canonicalize()?;
    let source = base.parent().context("missing base directory")?;
    ensure!(root != source, "stage into a separate corner directory");
    let plan: Value = serde_yaml::from_slice(&fs::read(&base)?)?;
    let roster: serde_json::Value = serde_json::from_slice(&fs::read(root.join("ensemble.json"))?)?;
    let instances = roster["instances"]
        .as_array()
        .context("missing ensemble instances")?;
    ensure!(!instances.is_empty(), "ensemble has no instances");
    let mut refs = BTreeMap::new();
    collect(&plan, &mut refs);
    let mut files = BTreeMap::new();
    for (name, template) in refs {
        let rel = relative(name)?;
        let src = source
            .join(&rel)
            .canonicalize()
            .with_context(|| format!("locating {name}"))?;
        ensure!(
            src.starts_with(source) && !src.starts_with(&root),
            "asset outside source or already in output: {name}"
        );
        let bytes = fs::read(src)?;
        let content = if template {
            without_gifts(&bytes, true).with_context(|| name.to_owned())?
        } else {
            bytes
        };
        ensure!(
            rel != Path::new("ensemble.json") && files.insert(rel, content).is_none(),
            "asset name collision: {name}"
        );
    }
    for item in instances {
        let label = item["label"].as_str().context("missing corner label")?;
        let rel = relative(&format!("{label}.yaml"))?;
        let src = root.join(&rel).canonicalize()?;
        ensure!(
            src.starts_with(&root) && src != base,
            "invalid corner path for {label}"
        );
        let bytes = without_gifts(&fs::read(src)?, false).with_context(|| label.to_owned())?;
        ensure!(
            files.insert(rel, bytes).is_none(),
            "duplicate corner or asset: {label}"
        );
    }
    let mut staged = Vec::new();
    for (rel, bytes) in files {
        let mut dir = root.clone();
        for part in rel.parent().context("missing parent")?.components() {
            dir.push(part);
            if !dir.try_exists()? {
                fs::create_dir(&dir)?;
            }
            ensure!(
                dir.symlink_metadata()?.is_dir(),
                "unsafe staging directory {}",
                dir.display()
            );
        }
        let mut file = tempfile::NamedTempFile::new_in(&dir)?;
        file.write_all(&bytes)?;
        staged.push((file, root.join(rel)));
    }
    for (file, path) in staged {
        file.persist(path)?;
    }
    eprintln!("Staged {} no-gift plans", instances.len());
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn inline_assets_and_engine_booleans_survive_staging() {
        let tmp = tempfile::tempdir().unwrap();
        let base = tmp.path();
        let corners = base.join("sweep");
        fs::create_dir(&corners).unwrap();
        let plan = base.join("base.yaml");
        fs::write(&plan,"accounts: [{lots_file: lots.csv, opening_basis_file: basis.yaml}]\nchildren: [{template: costs.yaml}, {template: costs.yaml}]\nlifecycle: price.csv\n").unwrap();
        for path in ["lots.csv", "basis.yaml", "price.csv"] {
            fs::write(base.join(path), b"original,bytes\r\n").unwrap();
        }
        let lines =
            "one_shot: [{name: gift_base_premium}, {name: gift_stretch_premium}, {name: keep}]";
        fs::write(base.join("costs.yaml"), lines).unwrap();
        fs::write(
            corners.join("ensemble.json"),
            r#"{"instances":[{"label":"one"}]}"#,
        )
        .unwrap();
        let path = corners.join("one.yaml");
        let run_case = || {
            run(StageArgs {
                corners: corners.clone(),
                base_plan: plan.clone(),
            })
        };
        fs::write(&path, "goals: [{id: child_gift_base}]").unwrap();
        assert!(run_case().is_err());
        assert!(!corners.join("costs.yaml").exists());
        fs::write(&path,"fx_risk: on\nflag: true\ngoals: [{id: child_gift_base}, {id: child_gift_stretch}, {id: keep}]").unwrap();
        run_case().unwrap();
        let result: Value = serde_yaml::from_slice(&fs::read(path).unwrap()).unwrap();
        assert_eq!(result["fx_risk"], "on");
        assert_eq!(result["flag"], true);
        assert_eq!(result["goals"].as_sequence().unwrap().len(), 1);
        assert_eq!(result["goals"][0]["id"], "keep");
        for path in ["lots.csv", "basis.yaml", "price.csv"] {
            assert_eq!(fs::read(corners.join(path)).unwrap(), b"original,bytes\r\n");
        }
        let staged: Value =
            serde_yaml::from_slice(&fs::read(corners.join("costs.yaml")).unwrap()).unwrap();
        assert_eq!(staged["one_shot"].as_sequence().unwrap().len(), 1);
        assert_eq!(staged["one_shot"][0]["name"], "keep");
        assert_eq!(fs::read_to_string(base.join("costs.yaml")).unwrap(), lines);
    }
    #[test]
    fn refuses_renamed_gifts_and_outside_paths() {
        assert!(without_gifts(b"lines: [{name: gift_base_premium}]", true).is_err());
        for path in ["../child", "/file", "sub/../other", r"..\relative"] {
            assert!(relative(path).is_err());
        }
    }
}
