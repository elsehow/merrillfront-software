//! Byte and input digests that bind a pretrade receipt to its sources.

use anyhow::{Context, Result};
use sha2::{Digest, Sha256};
use std::io::Read;
use std::path::Path;

pub fn hash_file(path: &Path) -> Result<String> {
    let mut file = std::fs::File::open(path)
        .with_context(|| format!("reading {} for provenance", path.display()))?;
    let mut hasher = Sha256::new();
    let mut buf = [0_u8; 65536];
    loop {
        let n = file.read(&mut buf)?;
        if n == 0 {
            break;
        }
        hasher.update(&buf[..n]);
    }
    Ok(format!("{:x}", hasher.finalize()))
}

/// Same expanded household and external lot bytes on both sides of the
/// writer/reducer seam. A raw YAML hash alone misses referenced cost changes.
pub fn inputs_sha256(plan: &plan_loader::schema::Plan, base: &Path) -> Result<String> {
    Ok(plan_loader::scoring_inputs_sha256(plan, base)?)
}
