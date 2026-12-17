//! Path policy for reviewed software and invented inputs.

use std::fs;
use std::path::Path;
use std::process::Command;

use crate::{Environment, GateResult, Stage};

const PRIVATE_DIRECTORY: &str = "the private planning directory outside this repository";
const ROOT_FILES: &[&str] = &[
    ".gitignore",
    "AGENTS.md",
    "README.md",
    "source-manifest.json",
];
const COMPONENTS: &[&str] = &["shared", "broker", "docs", "tools"];
const SOURCE_SUFFIXES: &[&str] = &[
    "rs", "py", "js", "jsx", "mjs", "ts", "tsx", "css", "html", "sh", "toml", "md", "lock", "lean",
];
const SOURCE_NAMES: &[&str] = &[
    ".gitignore",
    ".node-version",
    ".python-version",
    "land",
    "package.json",
    "package-lock.json",
    "tsconfig.json",
    "export-receipt.json",
    "node_toolchain.json",
    "lean-toolchain",
    "lake-manifest.json",
    "THIRD_PARTY_NOTICES.txt",
    "NOTICE.txt",
];
const INPUT_SUFFIXES: &[&str] = &["csv", "json", "jsonl", "yaml", "proptest-regressions"];
const INPUT_DIRECTORIES: &[&str] = &[
    "data",
    "examples",
    "fixtures",
    "golden_fixtures",
    "kaplan_fixtures",
    "score_goldens",
    "tests",
];

fn violation(name: &str) -> Option<String> {
    let Some((component, _)) = name.split_once('/') else {
        return (!ROOT_FILES.contains(&name)).then(|| format!(
            "only {} live at the repository root; move it to {PRIVATE_DIRECTORY}, or into shared/, broker/, docs/ or tools/ if it is reviewed software",
            ROOT_FILES.join(", ")
        ));
    };
    if !COMPONENTS.contains(&component) {
        return Some(format!(
            "{component}/ is not a software component; move it to {PRIVATE_DIRECTORY}, or add the component to the publish boundary policy if it is reviewed software"
        ));
    }
    let path = Path::new(name);
    let basename = path
        .file_name()
        .and_then(|part| part.to_str())
        .unwrap_or_default();
    let suffix = path
        .extension()
        .and_then(|part| part.to_str())
        .unwrap_or_default();
    if name == "tools/check"
        || SOURCE_NAMES.contains(&basename)
        || SOURCE_SUFFIXES.contains(&suffix)
    {
        return None;
    }
    if INPUT_SUFFIXES.contains(&suffix) {
        if let Some((parent, _)) = name.rsplit_once('/')
            && parent
                .split('/')
                .any(|part| INPUT_DIRECTORIES.contains(&part))
        {
            return None;
        }
        return Some(format!(
            ".{suffix} inputs are published only from {} directories; move an invented input into one of them and anything real to {PRIVATE_DIRECTORY}",
            INPUT_DIRECTORIES.join(", ")
        ));
    }
    let file_type = if suffix.is_empty() {
        basename.to_owned()
    } else {
        format!(".{suffix}")
    };
    Some(format!(
        "{file_type} is not a publishable file type; move it to {PRIVATE_DIRECTORY}, or add the type to the publish boundary policy if it is reviewed software"
    ))
}

fn git(root: &Path, env: &Environment, args: &[&str]) -> GateResult<String> {
    let stage = Stage::new(root, ["git"].into_iter().chain(args.iter().copied()));
    let output = stage
        .subprocess(env)
        .output()
        .map_err(|error| format!("{}: {error}", stage.label()))?;
    if !output.status.success() {
        return Err(format!(
            "{}: {}",
            stage.label(),
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    String::from_utf8(output.stdout).map_err(|error| format!("{}: {error}", stage.label()))
}

fn names(source: &str) -> impl Iterator<Item = &str> {
    source.split('\0').filter(|name| !name.is_empty())
}

pub(crate) fn boundary(root: &Path, env: &Environment, checkout: bool) -> GateResult<Vec<String>> {
    let tracked = git(root, env, &["ls-files", "-z"])?;
    let mut found: Vec<_> = names(&tracked)
        .filter_map(|name| violation(name).map(|reason| format!("{name}: {reason}")))
        .collect();
    if checkout {
        let untracked = git(
            root,
            env,
            &["ls-files", "--others", "--exclude-standard", "-z"],
        )?;
        found.extend(names(&untracked).map(|name| {
            format!("{name}: untracked file in the software checkout; move it to {PRIVATE_DIRECTORY}, or commit it on its own reviewed branch")
        }));
        let common = git(
            root,
            env,
            &["rev-parse", "--path-format=absolute", "--git-common-dir"],
        )?;
        let exclude = Path::new(common.trim_end_matches('\n')).join("info/exclude");
        if fs::metadata(&exclude).is_ok_and(|metadata| metadata.is_file()) {
            let rule = format!("--exclude-from={}", exclude.display());
            let ignored = git(
                root,
                env,
                &["ls-files", "--others", "--ignored", &rule, "-z"],
            )?;
            found.extend(names(&ignored).map(|name| {
                format!("{name}: hidden only by {}; a local ignore rule does not make a checkout publishable. Move it to {PRIVATE_DIRECTORY}", exclude.display())
            }));
        }
    }
    Ok(found)
}

pub(crate) fn markdown_only(root: &Path) -> GateResult<bool> {
    let output = Command::new("git")
        .current_dir(root)
        .args([
            "diff",
            "--name-only",
            "--no-renames",
            "-z",
            "origin/main...HEAD",
        ])
        .output()
        .map_err(|error| format!("reading the landing diff: {error}"))?;
    if !output.status.success() {
        return Err(format!(
            "reading the landing diff: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    let paths = String::from_utf8(output.stdout)
        .map_err(|error| format!("reading the landing diff: {error}"))?;
    Ok(names(&paths).all(|name| name.ends_with(".md")))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_reviewed_paths_and_declared_input_locations_are_accepted() {
        for name in [
            ".gitignore",
            "README.md",
            "shared/crates/sim/src/lib.rs",
            "shared/tools/land",
            "shared/data/tax/brackets.yaml",
            "shared/spec/Merrillfront/Core/Account.lean",
            "shared/spec/lean-toolchain",
            "shared/spec/lake-manifest.json",
            "broker/package.json",
            "broker/tests/planner/fixtures/positions.csv",
            "tools/check",
            "docs/remote-development.md",
        ] {
            assert_eq!(violation(name), None, "{name}");
        }
        for name in [
            "transactions.csv",
            "paper.pdf",
            "resume.md",
            "household-notes.md",
            ".setup/tool/archive.tar.gz",
            "broker/src/planner/holdings.csv",
            "shared/tools/facts/flex-report.xml",
            "docs/statement.pdf",
            "broker/static/screenshot.png",
            "shared/state/selection.json",
            "private/notes.md",
            "shared/data/check",
        ] {
            assert!(
                violation(name).unwrap().contains(PRIVATE_DIRECTORY),
                "{name}"
            );
        }
    }
}
