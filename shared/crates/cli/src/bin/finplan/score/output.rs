//! Digests shared by the pretrade receipts.

/// Lowercase-hex SHA-256 of `bytes`. Used by the run-manifest to fingerprint
/// the plan file (detects YAML drift between two runs whose scores disagree).
pub(super) fn sha256_hex(bytes: &[u8]) -> String {
    use sha2::{Digest, Sha256};
    Sha256::digest(bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}
