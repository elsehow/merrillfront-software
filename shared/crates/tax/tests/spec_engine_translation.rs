//! The translations of the proved tax engine and of the proved household are
//! of their current sources.

use sha2::{Digest, Sha256};
use std::path::Path;

/// A proof is about the Lean that Charon and Aeneas translate from a crate in
/// `shared/spec`. The crate's `extract.sh` records the SHA-256 of each source
/// file and of the translation beside it. If any has changed since, the proof
/// may be about other code than the crate's.
fn is_of(krate: &str, record: &str, files: &[&str]) {
    let rust = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../spec")
        .join(krate);
    let recorded =
        std::fs::read_to_string(rust.join(record)).expect("extract.sh records what it translated");
    let mut checked = Vec::new();
    for line in recorded.lines().filter(|line| !line.starts_with('#')) {
        let (path, hash) = line
            .split_once(" = ")
            .map(|(path, hash)| (path.trim_matches('"'), hash.trim_matches('"')))
            .expect("a line `\"path\" = \"hash\"`");
        let bytes = std::fs::read(rust.join(path)).expect("a file extract.sh recorded");
        assert_eq!(
            format!("{:x}", Sha256::digest(&bytes)),
            hash,
            "{path} has changed since it was translated: run `sh shared/spec/{krate}/extract.sh`, \
             then `lake build` in `shared/spec`"
        );
        checked.push(path);
    }
    assert_eq!(checked, files);
}

#[test]
fn the_proof_is_about_this_tax_engine() {
    is_of(
        "rust",
        "../Merrillfront/Law/Extracted/Taxes.sha256.toml",
        &[
            "../taxes/src/lib.rs",
            "../taxes/src/schedule.rs",
            "../taxes/src/us.rs",
            "../taxes/src/canada.rs",
            "../taxes/src/treaty.rs",
            "../taxes/src/returns.rs",
            "../taxes/src/returns/reading.rs",
            "../taxes/src/returns/filing.rs",
            "../taxes/src/returns/treaty_stage.rs",
            "../taxes/src/returns/sales.rs",
            "../taxes/src/returns/us_returns.rs",
            "../taxes/src/returns/carrying.rs",
            "../taxes/src/currency.rs",
            "../taxes/src/holding.rs",
            "../taxes/src/paying.rs",
            "../Merrillfront/Law/Extracted/Taxes.lean",
        ],
    );
}

#[test]
fn the_proof_is_about_this_household() {
    is_of(
        "household",
        "../Merrillfront/Program/Extracted/Household.sha256.toml",
        &[
            "src/lib.rs",
            "src/act.rs",
            "src/figures.rs",
            "src/law.rs",
            "src/rule.rs",
            "../Merrillfront/Program/Extracted/Household.lean",
        ],
    );
}

/// Each public function of the paydays has a proof (`Coverage.lean`).
#[test]
fn the_paydays_have_proof_links() {
    let index = include_str!("../../../spec/Coverage.lean");
    let source = include_str!("../../../spec/taxes/src/paying.rs");
    for line in source.lines() {
        if let Some(name) = line.strip_prefix("pub fn ") {
            let name = name.split('(').next().unwrap();
            let row = format!("covers ``taxes.paying.{name} ");
            assert!(index.contains(&row), "Review proof links for {name}");
        }
    }
}
