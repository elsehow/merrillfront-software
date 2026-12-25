//! The books production keeps its accounts in are the books proved in
//! `shared/spec` to meet the Lean specification.

use sha2::{Digest, Sha256};
use std::path::Path;

/// The proof is about `Merrillfront/Core/Extracted/Books.lean`, which Charon
/// and Aeneas translate from `shared/spec/rust/src`. `extract.sh`
/// records the SHA-256 of each file beside the translation. If any has changed
/// since, the proof may be about other code than this crate's.
#[test]
fn the_proof_is_about_these_books() {
    let rust = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../spec/rust");
    let recorded =
        std::fs::read_to_string(rust.join("../Merrillfront/Core/Extracted/Books.sha256.toml"))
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
            "src/lib.rs",
            "src/broker_cash.rs",
            "src/rounding.rs",
            "src/basket.rs",
            "src/choice.rs",
            "src/companies.rs",
            "src/decide.rs",
            "src/answer.rs",
            "src/postings.rs",
            "../Merrillfront/Core/Extracted/Books.lean"
        ]
    );
}

/// Inventory the explicit public functions of the base book interface.
/// Lean checks the theorem references. This test catches an omitted operation
/// when that interface changes, including a public method added to Books.
#[test]
fn public_book_operations_have_proof_links() {
    let source = include_str!("../../../spec/rust/src/lib.rs");
    let index = include_str!("../../../spec/Coverage.lean");
    let mut operations = source
        .lines()
        .filter_map(|line| line.trim_start().strip_prefix("pub fn "))
        .map(|name| name.split_once('(').unwrap().0)
        .collect::<Vec<_>>();
    let mut links = index
        .lines()
        .filter_map(|line| line.trim_start().strip_prefix("covers ``books."))
        .filter(|row| {
            !row.starts_with("broker_cash.")
                && !row.starts_with("rounding.")
                && !row.starts_with("basket.")
                && !row.starts_with("choice.")
                && !row.starts_with("companies.")
                && !row.starts_with("decide.")
                && !row.starts_with("answer.")
                && !row.starts_with("postings.")
        })
        .map(|row| {
            row.split_whitespace()
                .next()
                .unwrap()
                .rsplit('.')
                .next()
                .unwrap()
        })
        .collect::<Vec<_>>();
    operations.sort_unstable();
    links.sort_unstable();
    links.dedup();
    assert!(!operations.is_empty());
    assert_eq!(
        operations, links,
        "Review the book contract in Coverage.lean"
    );
}

#[test]
fn public_order_and_rounding_operations_have_proof_links() {
    let index = include_str!("../../../spec/Coverage.lean");
    for (module, source) in [
        (
            "books.broker_cash",
            include_str!("../../../spec/rust/src/broker_cash.rs"),
        ),
        (
            "books.rounding",
            include_str!("../../../spec/rust/src/rounding.rs"),
        ),
        (
            "books.basket",
            include_str!("../../../spec/rust/src/basket.rs"),
        ),
        (
            "books.choice",
            include_str!("../../../spec/rust/src/choice.rs"),
        ),
        (
            "books.companies",
            include_str!("../../../spec/rust/src/companies.rs"),
        ),
        (
            "books.decide",
            include_str!("../../../spec/rust/src/decide.rs"),
        ),
        (
            "books.answer",
            include_str!("../../../spec/rust/src/answer.rs"),
        ),
        (
            "books.postings",
            include_str!("../../../spec/rust/src/postings.rs"),
        ),
        (
            "taxes.paying",
            include_str!("../../../spec/taxes/src/paying.rs"),
        ),
    ] {
        for name in source
            .lines()
            .filter_map(|line| line.trim_start().strip_prefix("pub fn "))
            .map(|name| name.split(['(', '<']).next().unwrap())
        {
            assert!(
                index.contains(&format!("covers ``{module}.{name} ")),
                "Review proof links for {module}.{name}"
            );
        }
    }
}
