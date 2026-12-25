//! The translations of the proved tax engine and of the proved household are
//! of their current sources.

use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};

/// A proof is about the Lean that Charon and Aeneas translate from a crate in
/// `shared/spec`. `extract.sh` there records the SHA-256 of each of the crate's
/// sources and of the translation, beside it. If any has changed since, the
/// proof may be about other code than the crate's.
fn is_of(krate: &str, translation: &str) {
    let spec = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../spec");
    let mut files = Vec::new();
    sources(&spec.join(krate).join("src"), &mut files);
    files.push(spec.join(translation).with_extension("lean"));
    let hash = |file: &PathBuf| {
        let path = file.strip_prefix(&spec).unwrap().display();
        let bytes = std::fs::read(file).unwrap();
        format!("\"{path}\" = \"{:x}\"", Sha256::digest(&bytes))
    };
    let mut now: Vec<_> = files.iter().map(hash).collect();
    now.sort();
    let recorded = spec.join(translation).with_extension("sha256.toml");
    let recorded =
        std::fs::read_to_string(recorded).expect("extract.sh records what it translated");
    let mut recorded: Vec<_> = recorded.lines().filter(|l| !l.starts_with('#')).collect();
    recorded.sort();
    assert_eq!(
        now, recorded,
        "{krate} has changed since it was translated: run `sh shared/spec/extract.sh`, then \
         `lake build` in `shared/spec`"
    );
}

fn sources(dir: &Path, files: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        match path.is_dir() {
            true => sources(&path, files),
            false => files.push(path),
        }
    }
}

#[test]
fn the_proof_is_about_this_tax_engine() {
    is_of("taxes", "Merrillfront/Law/Extracted/Taxes");
}

#[test]
fn the_proof_is_about_this_household() {
    is_of("household", "Merrillfront/Program/Extracted/Household");
}

/// Each public function of the paydays has a proof (`Coverage.lean`).
#[test]
fn the_paydays_have_proof_links() {
    let index = include_str!("../../../spec/Coverage.lean");
    let source = include_str!("../../../spec/taxes/src/paying.rs");
    for line in source.lines() {
        if let Some(name) = line.trim_start().strip_prefix("pub fn ") {
            let name = name.split('(').next().unwrap();
            let row = format!("covers ``taxes.paying.{name} ");
            assert!(index.contains(&row), "Review proof links for {name}");
        }
    }
}
