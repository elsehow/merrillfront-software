//! The home a path occupies each month: bedrooms and niceness, read from the
//! native occupied phase, rung and tenure. Raw evidence for the trade
//! comparison's records; no score is made from it here.
use anyhow::{Result, ensure};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Home {
    pub bedrooms: u32,
    pub niceness_percentile: u32,
}
impl Home {
    pub fn quality(&self) -> Result<f64> {
        ensure!(
            self.bedrooms > 0 && self.niceness_percentile <= 100,
            "invalid housing characteristics"
        );
        Ok(f64::from(self.bedrooms) * f64::from(self.niceness_percentile))
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Period {
    pub month: u32,
    pub phase: Option<String>,
    /// Null means characteristics unavailable, never an invented zero home.
    pub home: Option<Home>,
    /// Existing native 99% essential-funding requirement; not a new penalty.
    pub funded: bool,
}

/// Lookup of native occupied phase/rung/tenure against the bound policy's
/// catalogue. Conflicting catalogues across policy branches are unavailable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Choice {
    pub phase: String,
    pub rung: u8,
    pub owned: bool,
    pub home: Home,
}
