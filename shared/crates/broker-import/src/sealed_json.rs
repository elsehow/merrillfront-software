//! Canonical JSON for reference receipts shared with Python's comparison contract.

use std::fmt::Write;

use anyhow::{Context, Result};
use serde_json::Value;

use crate::sha256;

pub(crate) fn seal(mut receipt: Value) -> Result<Value> {
    receipt
        .as_object_mut()
        .context("receipt must be a JSON object")?
        .remove("content_sha256");
    receipt.sort_all_objects();
    // Receipt numbers are integers. Decimal observations are strings so the
    // Python and Rust encoders can reproduce the same v1 content identity.
    let mut ascii = String::new();
    for character in serde_json::to_string(&receipt)?.chars() {
        if character <= '\u{7e}' {
            ascii.push(character);
        } else {
            for unit in character.encode_utf16(&mut [0; 2]) {
                write!(ascii, "\\u{unit:04x}")?;
            }
        }
    }
    receipt["content_sha256"] = sha256(ascii.as_bytes()).into();
    Ok(receipt)
}
