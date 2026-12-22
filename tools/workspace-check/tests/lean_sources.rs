//! The Lean specification proves nothing it assumes: no `.lean` file under
//! `shared/spec`, the translations included, declares an axiom or leaves a
//! proof to `sorry`, `native_decide`, `opaque` or `implemented_by`. The words
//! are refused anywhere in a file, comments included, so none can hide in a
//! form the scan does not parse. Lake's own packages (`.lake`) are outside it.
//! An axiom arriving through an import is caught in Lean, where `Coverage`
//! checks what its theorems depend on.

use std::fs;
use std::path::{Path, PathBuf};

const REFUSED: [&str; 5] = [
    "axiom",
    "sorry",
    "native_decide",
    "opaque",
    "implemented_by",
];

fn spec() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../shared/spec")
}

fn lean_files(dir: &Path, found: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            if path.file_name().is_some_and(|name| name != ".lake") {
                lean_files(&path, found);
            }
        } else if path.extension().is_some_and(|ext| ext == "lean") {
            found.push(path);
        }
    }
}

/// Whether `c` can continue a Lean identifier, so a refused word inside a
/// longer name (`axioms`, `sorryAx`) is not the word itself.
fn part_of_name(c: char) -> bool {
    c.is_alphanumeric() || matches!(c, '_' | '\'' | '!' | '?')
}

/// The refused words in `text`, each with its line.
fn refused_in(text: &str) -> Vec<(usize, &'static str)> {
    let mut hits = Vec::new();
    for (number, line) in text.lines().enumerate() {
        for word in REFUSED {
            for (at, _) in line.match_indices(word) {
                let before = line[..at].chars().next_back();
                let after = line[at + word.len()..].chars().next();
                if !before.is_some_and(part_of_name) && !after.is_some_and(part_of_name) {
                    hits.push((number + 1, word));
                }
            }
        }
    }
    hits
}

#[test]
fn the_scan_finds_the_words_and_only_the_words() {
    assert_eq!(refused_in("axiom foo : True"), vec![(1, "axiom")]);
    assert_eq!(refused_in("x\n  := by sorry"), vec![(2, "sorry")]);
    assert_eq!(refused_in("by native_decide"), vec![(1, "native_decide")]);
    assert_eq!(
        refused_in("@[implemented_by f] opaque g : Nat"),
        vec![(1, "opaque"), (1, "implemented_by")]
    );
    assert!(refused_in("the standard axioms; sorryAx; my_axiom; opaque_x").is_empty());
    assert_eq!(
        refused_in("(sorry).elim; X.sorry"),
        vec![(1, "sorry"), (1, "sorry")]
    );
}

#[test]
fn no_lean_file_assumes_what_it_does_not_prove() {
    let spec = spec();
    let mut files = Vec::new();
    lean_files(&spec, &mut files);
    assert!(
        files.iter().any(|file| file.ends_with("Coverage.lean")),
        "the scan did not reach the specification"
    );
    let mut found = Vec::new();
    for file in &files {
        let text = fs::read_to_string(file).unwrap();
        for (line, word) in refused_in(&text) {
            let name = file.strip_prefix(&spec).unwrap_or(file);
            found.push(format!("{}:{line}: {word}", name.display()));
        }
    }
    assert!(
        found.is_empty(),
        "refused in the specification:\n{}",
        found.join("\n")
    );
}
