//! The programs are layered tax, rebalancer, forecaster (`docs/interfaces.md`):
//! a program names nothing of the programs above it. The tax program's sources
//! never name the rebalancer or the forecaster's crates, and the rebalancer
//! crate never names the forecaster's.

use std::fs;
use std::path::{Path, PathBuf};

use crate::GateResult;

const FORECASTER: &[&str] = &["forecast", "strategy"];

/// A source tree and the words it must not contain.
struct Rule {
    paths: &'static [&'static str],
    forbidden: &'static [&'static str],
}

const RULES: &[Rule] = &[
    Rule {
        paths: &[
            "shared/crates/cli/src/bin/finplan-tax.rs",
            "shared/crates/cli/src/bin/finplan_tax",
        ],
        forbidden: &["rebalance", "forecast", "strategy"],
    },
    Rule {
        paths: &["shared/crates/rebalance/src"],
        forbidden: FORECASTER,
    },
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

fn check(root: &Path, rules: &[Rule]) -> GateResult<Vec<String>> {
    let mut problems = Vec::new();
    for rule in rules {
        let mut files = Vec::new();
        for path in rule.paths {
            sources(&root.join(path), &mut files)?;
        }
        files.sort();
        for file in files {
            let text = fs::read_to_string(&file)
                .map_err(|error| format!("reading {}: {error}", file.display()))?;
            let relative = file.strip_prefix(root).map_err(|error| error.to_string())?;
            for word in rule.forbidden {
                if names(&text, word) {
                    problems.push(format!(
                        "{}: names `{word}`, which is in a higher program",
                        relative.display()
                    ));
                }
            }
        }
    }
    Ok(problems)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::shared::Scratch;

    #[test]
    fn lower_programs_name_nothing_above_them() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        assert_eq!(check(&root, RULES).unwrap(), Vec::<String>::new());
    }

    #[test]
    fn whole_words_only() {
        assert!(names("use forecast::run;", "forecast"));
        assert!(names("// the rebalance rule", "rebalance"));
        assert!(!names("forecasts forecaster", "forecast"));
        assert!(!names("rebalancer", "rebalance"));
    }

    #[test]
    fn reports_each_word_in_each_file() {
        let scratch = Scratch::new().unwrap();
        for (name, source) in [
            ("tax/bin.rs", "use rebalance::cash;\nfn main() {}\n"),
            (
                "tax/part/more.rs",
                "use forecast::run;\nuse strategy::go;\n",
            ),
            ("tax/part/clean.rs", "fn clean() {}\n"),
            ("rule/lib.rs", "use strategy::score;\n"),
            ("rule/other.rs", "use rebalance::cash;\n"),
        ] {
            let path = scratch.0.join(name);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, source).unwrap();
        }
        let rules = [
            Rule {
                paths: &["tax"],
                forbidden: &["rebalance", "forecast", "strategy"],
            },
            Rule {
                paths: &["rule"],
                forbidden: FORECASTER,
            },
        ];
        assert_eq!(
            check(&scratch.0, &rules).unwrap(),
            [
                "tax/bin.rs: names `rebalance`, which is in a higher program",
                "tax/part/more.rs: names `forecast`, which is in a higher program",
                "tax/part/more.rs: names `strategy`, which is in a higher program",
                "rule/lib.rs: names `strategy`, which is in a higher program",
            ]
        );
    }
}
