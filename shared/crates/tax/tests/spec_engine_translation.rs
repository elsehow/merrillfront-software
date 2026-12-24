//! The proved tax engine's translation is of its current source.

use sha2::{Digest, Sha256};
use std::path::Path;

/// The proof is about `Merrillfront/Law/Extracted/Taxes.lean`, which Charon
/// and Aeneas translate from `shared/spec/taxes/src`. `extract.sh` records the
/// SHA-256 of each source file and of the translation beside it. If any has
/// changed since, the proof may be about other code than the engine's.
#[test]
fn the_proof_is_about_this_tax_engine() {
    let rust = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../spec/rust");
    let recorded =
        std::fs::read_to_string(rust.join("../Merrillfront/Law/Extracted/Taxes.sha256.toml"))
            .expect("extract.sh records what it translated");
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
            "{path} has changed since it was translated: run `sh shared/spec/rust/extract.sh`, \
             then `lake build` in `shared/spec`"
        );
        checked.push(path);
    }
    assert_eq!(
        checked,
        [
            "../taxes/src/lib.rs",
            "../taxes/src/schedule.rs",
            "../taxes/src/us.rs",
            "../taxes/src/canada.rs",
            "../taxes/src/treaty.rs",
            "../taxes/src/returns.rs",
            "../taxes/src/returns/sales.rs",
            "../taxes/src/returns/member_sales.rs",
            "../taxes/src/returns/reading.rs",
            "../taxes/src/currency.rs",
            "../taxes/src/holding.rs",
            "../taxes/src/canadian_claims.rs",
            "../taxes/src/payroll.rs",
            "../taxes/src/account.rs",
            "../Merrillfront/Law/Extracted/Taxes.lean"
        ]
    );
}
