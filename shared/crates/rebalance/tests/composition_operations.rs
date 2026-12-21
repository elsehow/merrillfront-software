//! The composition operations answer what the retired `finplan` commands
//! printed. `fixtures/composition/old-output` holds what each command printed,
//! captured before the command was removed, for the invented requests beside it.
use serde_json::{Value, json};
use std::fs;
use std::path::Path;

fn fixture(path: &str) -> Vec<u8> {
    fs::read(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/composition")
            .join(path),
    )
    .unwrap()
}

/// Operation name, request file, and the file the old command's output is in.
const OPERATIONS: [(&str, &str); 5] = [
    ("composition_project", "composition-project"),
    ("composition_optimizer", "composition-optimizer"),
    ("composition_review", "composition-review"),
    ("rebalance_warnings", "rebalance-warnings"),
    ("classify_securities", "classify-securities"),
];

#[test]
fn each_operation_replies_what_the_old_command_printed() {
    for (operation, name) in OPERATIONS {
        let request: Value = serde_json::from_slice(&fixture(&format!("{name}.json"))).unwrap();
        let wire =
            serde_json::to_vec(&json!({"operation": operation, "request": request})).unwrap();
        let reply = rebalance::run(&wire).unwrap_or_else(|e| panic!("{operation}: {e}"));
        let old: Value =
            serde_json::from_slice(&fixture(&format!("old-output/{name}.json"))).unwrap();
        // Same JSON value; compared again as canonical bytes so no number or
        // string differs in spelling.
        assert_eq!(reply, old, "{operation}");
        assert_eq!(
            serde_json::to_string(&reply).unwrap(),
            serde_json::to_string(&old).unwrap(),
            "{operation}"
        );
    }
}

#[test]
fn a_classification_names_at_least_one_symbol_and_unknown_fields_are_refused() {
    for request in [
        json!({"operation": "classify_securities", "request": {"symbols": []}}),
        json!({"operation": "classify_securities", "request": {"symbols": ["VT"], "x": 1}}),
        json!({"operation": "composition_project", "request": {}}),
    ] {
        assert!(rebalance::run(&serde_json::to_vec(&request).unwrap()).is_err());
    }
}
