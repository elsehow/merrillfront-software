use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use crate::GateResult;

const LAYERS: &[&str] = &["Core", "Law", "Program", "Household", "Simulator"];

fn lean_modules(directory: &Path, modules: &mut Vec<PathBuf>) -> GateResult<()> {
    for entry in fs::read_dir(directory)
        .map_err(|error| format!("reading {}: {error}", directory.display()))?
    {
        let entry = entry.map_err(|error| format!("reading {}: {error}", directory.display()))?;
        let path = entry.path();
        let kind = entry
            .file_type()
            .map_err(|error| format!("reading {}: {error}", path.display()))?;
        if kind.is_dir() {
            lean_modules(&path, modules)?;
        } else if path.extension().is_some_and(|ext| ext == "lean") {
            modules.push(path);
        }
    }
    Ok(())
}

fn imports(source: &str) -> Vec<&str> {
    let mut imports = Vec::new();
    for line in source.lines() {
        let mut words = line.split_whitespace();
        let Some(first) = words.next() else { continue };
        if first == "module" || first.starts_with("--") {
            continue;
        }
        let keyword = std::iter::once(first)
            .chain(&mut words)
            .find(|token| !["public", "meta", "private"].contains(token));
        match (keyword, words.next()) {
            (Some("import"), Some("all")) => imports.extend(words.next()),
            (Some("import"), Some(module)) => imports.push(module),
            _ => break,
        }
    }
    imports
}

fn read(path: &Path) -> GateResult<String> {
    fs::read_to_string(path).map_err(|error| format!("reading {}: {error}", path.display()))
}

fn check(spec: &Path) -> GateResult<Vec<String>> {
    let mut paths = Vec::new();
    lean_modules(spec, &mut paths)?;
    if paths.is_empty() {
        return Err(format!("no Lean modules in {}", spec.display()));
    }
    paths.sort();
    let mut dependencies = BTreeMap::new();
    let mut problems = Vec::new();
    for path in &paths {
        let relative = path.strip_prefix(spec).map_err(|error| error.to_string())?;
        let module = relative.with_extension("");
        let source = read(path)?;
        let imports = imports(&source);
        dependencies.insert(
            format!(
                "Merrillfront.{}",
                module.to_string_lossy().replace('/', ".")
            ),
            imports
                .iter()
                .map(|name| (*name).to_string())
                .collect::<Vec<_>>(),
        );
        let relative = relative.display();
        let layer = module.iter().next().and_then(|part| part.to_str());
        let Some((index, &layer)) = LAYERS
            .iter()
            .enumerate()
            .find(|&(_, name)| Some(*name) == layer && module.iter().count() > 1)
        else {
            problems.push(format!(
                "{relative}: in no layer; move it under one of {}",
                LAYERS.join(", ")
            ));
            continue;
        };
        for module in imports {
            let mut parts = module.split('.');
            if parts.next() != Some("Merrillfront") {
                continue;
            }
            let target = parts.next();
            if let Some((target_index, &target)) = LAYERS
                .iter()
                .enumerate()
                .find(|&(_, name)| Some(*name) == target && parts.clone().next().is_some())
            {
                if target_index > index {
                    problems.push(format!(
                        "{relative}: {layer} imports {module}, from {target}, a higher layer"
                    ));
                }
            } else {
                problems.push(format!(
                    "{relative}: imports {module}, which is in no layer"
                ));
            }
        }
    }
    let umbrella = read(&spec.with_extension("lean"))?;
    let mut pending: Vec<_> = imports(&umbrella).into_iter().map(str::to_owned).collect();
    while let Some(module) = pending.pop() {
        if let Some(imports) = dependencies.remove(&module) {
            pending.extend(imports);
        }
    }
    problems.extend(
        dependencies
            .into_keys()
            .map(|module| format!("{module}: not reached by the default Lean build")),
    );
    Ok(problems)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::shared::Scratch;

    #[test]
    fn specification_layers_and_default_build_cover_every_module() {
        let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../shared/spec/Merrillfront");
        assert_eq!(check(&source).unwrap(), Vec::<String>::new());
    }

    #[test]
    fn only_the_header_is_read() {
        assert_eq!(
            imports("public import all Merrillfront.Core.Time"),
            ["Merrillfront.Core.Time"]
        );
        let source = "-- generated\nmodule\npublic import Aeneas\n\n/-!\nimport Merrillfront.Simulator.Death.Spec\n-/\nimport Merrillfront.Simulator.Death.Spec\n";
        assert_eq!(imports(source), ["Aeneas"]);
    }

    #[test]
    fn reports_invalid_dependencies_and_unbuilt_modules() {
        let scratch = Scratch::new().unwrap();
        for (name, source) in [
            (
                "Merrillfront.lean",
                "module\npublic import Merrillfront.Law.Return\n",
            ),
            (
                "Merrillfront/Law/Return.lean",
                "module\nimport Merrillfront.Core.Time\nimport Merrillfront.Household.Spec\n",
            ),
            (
                "Merrillfront/Core/Time.lean",
                "module\nimport Merrillfront.Simulator.Death.Spec\nimport Merrillfront.Tax.Spec\n",
            ),
            (
                "Merrillfront/Simulator/Death/Spec.lean",
                "module\nimport Merrillfront.Household.Spec\n",
            ),
            (
                "Merrillfront/Household/Spec.lean",
                "module\nimport Merrillfront.Law.Return\n",
            ),
            (
                "Merrillfront/Law/Example.lean",
                "module\nimport Merrillfront.Law.Return\n",
            ),
            ("Merrillfront/Ledger/Spec.lean", "module\n"),
        ] {
            let path = scratch.0.join(name);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, source).unwrap();
        }
        assert_eq!(
            check(&scratch.0.join("Merrillfront")).unwrap(),
            [
                "Core/Time.lean: Core imports Merrillfront.Simulator.Death.Spec, from Simulator, a higher layer",
                "Core/Time.lean: imports Merrillfront.Tax.Spec, which is in no layer",
                "Law/Return.lean: Law imports Merrillfront.Household.Spec, from Household, a higher layer",
                "Ledger/Spec.lean: in no layer; move it under one of Core, Law, Program, Household, Simulator",
                "Merrillfront.Law.Example: not reached by the default Lean build",
                "Merrillfront.Ledger.Spec: not reached by the default Lean build",
            ]
        );
    }
}
