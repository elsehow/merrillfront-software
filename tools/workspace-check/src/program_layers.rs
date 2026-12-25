//! The forecast is above the tax program (`docs/interfaces.md`), whose sources
//! never name it.

use std::fs;
use std::path::{Path, PathBuf};

use crate::GateResult;

const TAX_PROGRAM: &[&str] = &[
    "shared/crates/cli/src/bin/finplan-tax.rs",
    "shared/crates/cli/src/bin/finplan_tax",
];

fn sources(path: &Path, files: &mut Vec<PathBuf>) -> GateResult<()> {
    let name = path.display();
    let meta = fs::metadata(path).map_err(|error| format!("reading {name}: {error}"))?;
    if meta.is_dir() {
        let entries = fs::read_dir(path).map_err(|error| format!("reading {name}: {error}"))?;
        for entry in entries {
            sources(&entry.map_err(|error| error.to_string())?.path(), files)?;
        }
    } else if path.extension().is_some_and(|ext| ext == "rs") {
        files.push(path.to_path_buf());
    }
    Ok(())
}

fn names(source: &str, word: &str) -> bool {
    source
        .split(|c: char| !(c.is_alphanumeric() || c == '_'))
        .any(|token| token == word)
}

/// The files under `paths` that name `word`.
fn check(root: &Path, paths: &[&str], word: &str) -> GateResult<Vec<String>> {
    let mut files = Vec::new();
    for path in paths {
        sources(&root.join(path), &mut files)?;
    }
    files.sort();
    let mut problems = Vec::new();
    for file in files {
        let text = fs::read_to_string(&file)
            .map_err(|error| format!("reading {}: {error}", file.display()))?;
        let relative = file.strip_prefix(root).map_err(|error| error.to_string())?;
        if names(&text, word) {
            problems.push(format!(
                "{}: names `{word}`, which is in a higher program",
                relative.display()
            ));
        }
    }
    Ok(problems)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::shared::Scratch;

    #[test]
    fn the_tax_program_names_nothing_above_it() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        assert_eq!(
            check(&root, TAX_PROGRAM, "forecast").unwrap(),
            Vec::<String>::new()
        );
    }

    #[test]
    fn whole_words_only() {
        assert!(names("use forecast::run;", "forecast"));
        assert!(names("// the forecast rule", "forecast"));
        assert!(!names("forecasts forecaster", "forecast"));
    }

    #[test]
    fn reports_each_file_that_names_it() {
        let scratch = Scratch::new().unwrap();
        for (name, source) in [
            ("tax/bin.rs", "use forecast::cash;\nfn main() {}\n"),
            ("tax/part/more.rs", "use tax::go;\nuse forecast::run;\n"),
            ("tax/part/clean.rs", "fn clean() {}\n"),
            ("other/lib.rs", "use forecast::score;\n"),
        ] {
            let path = scratch.0.join(name);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, source).unwrap();
        }
        assert_eq!(
            check(&scratch.0, &["tax"], "forecast").unwrap(),
            [
                "tax/bin.rs: names `forecast`, which is in a higher program",
                "tax/part/more.rs: names `forecast`, which is in a higher program",
            ]
        );
    }
}
