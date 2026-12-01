//! Shared empirical relative-return panel. Market, tax, goals and policy stay
//! in their existing native implementations. No security alpha or position bonus.
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

pub const METHOD: &str = "empirical-relative-gross-core-bootstrap-v2";
// A separate panel/calendar requires a separate stream, not a falsely shared
// date index. Every candidate/security still uses this same residual stream.
const RESIDUAL_STREAM: u64 = 0x5345435552495459;

#[derive(Debug, Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct SecurityRiskModel {
    pub schema_version: u32,
    pub method: String,
    pub calibrated_on: String,
    pub block_months: usize,
    /// Every security shares the same historical residual-month columns.
    pub months: Vec<String>,
    pub securities: BTreeMap<String, Vec<f64>>,
    pub provenance: serde_json::Value,
}
impl SecurityRiskModel {
    pub fn validate(&self) -> Result<(), String> {
        if self.schema_version != 1
            || self.method != METHOD
            || self.months.len() < 24
            || self.block_months == 0
            || self.block_months > self.months.len()
            || self.months.len() > u32::MAX as usize
            || self.securities.is_empty()
        {
            return Err("invalid security risk schema, method or panel length".into());
        }
        for (symbol, gross) in &self.securities {
            if symbol.is_empty()
                || gross.len() != self.months.len()
                || gross.iter().any(|g| !g.is_finite() || *g <= 0.0)
                || (gross.iter().sum::<f64>() / gross.len() as f64 - 1.0).abs() > 1e-8
            {
                return Err(format!(
                    "invalid or non-zero-alpha security panel: {symbol}"
                ));
            }
        }
        for reference in ["VT", "SYNTH_STOCKS"] {
            if !self
                .securities
                .get(reference)
                .is_some_and(|v| v.iter().all(|x| (*x - 1.0).abs() < 1e-10))
            {
                return Err(format!("reference sleeve must be unchanged: {reference}"));
            }
        }
        Ok(())
    }

    /// Zero-alpha control for constructing a planning reference. Keep security
    /// identities and lot accounting; remove residual surprises only in this
    /// deterministic control. The scored model remains unchanged.
    pub fn neutral_reference(&self) -> Result<Self, String> {
        self.validate()?;
        let mut control = self.clone();
        for series in control.securities.values_mut() {
            series.fill(1.);
        }
        Ok(control)
    }

    /// One native bootstrap implementation for market and residual panels.
    /// The runner computes these rows once per path, including paused sessions.
    pub(crate) fn sampled_rows(&self, seed: u64, months: u32) -> Vec<u32> {
        crate::block_bootstrap::block_bootstrap_indices(
            seed ^ RESIDUAL_STREAM,
            self.block_months as u32,
            0,
            months,
            self.months.len() as u32,
        )
    }

    pub(crate) fn factors_at(&self, row: u32) -> BTreeMap<String, f64> {
        self.securities
            .iter()
            .map(|(symbol, values)| (symbol.clone(), values[row as usize]))
            .collect()
    }

    /// Random-access convenience for diagnostics. Path execution retains the
    /// complete row vector rather than regenerating its prefix every month.
    pub fn factors(&self, seed: u64, month: usize) -> BTreeMap<String, f64> {
        let count = u32::try_from(month)
            .expect("residual month overflow")
            .checked_add(1)
            .expect("residual horizon overflow");
        self.factors_at(self.sampled_rows(seed, count)[month])
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn model() -> SecurityRiskModel {
        SecurityRiskModel {
            schema_version: 1,
            method: METHOD.into(),
            calibrated_on: "2026-10-05".into(),
            block_months: 3,
            months: (0..24).map(|i| i.to_string()).collect(),
            securities: BTreeMap::from([
                (
                    "A".into(),
                    (0..24)
                        .map(|i| if i % 2 == 0 { 0.5 } else { 1.5 })
                        .collect(),
                ),
                (
                    "FUND".into(),
                    (0..24)
                        .map(|i| if i % 2 == 0 { 0.95 } else { 1.05 })
                        .collect(),
                ),
                ("VT".into(), vec![1.0; 24]),
                ("SYNTH_STOCKS".into(), vec![1.0; 24]),
            ]),
            provenance: serde_json::json!({"synthetic":true}),
        }
    }
    #[test]
    fn company_and_fund_have_the_same_shock_and_no_alpha() {
        let model = model();
        model.validate().unwrap();
        for month in 0..200 {
            let r = model.factors(42, month);
            assert!((r["FUND"] - 1.0 - 0.1 * (r["A"] - 1.0)).abs() < 1e-12);
            assert_eq!(r, model.factors(42, month));
            assert_eq!(r["VT"], 1.0);
        }
    }
    #[test]
    fn reference_removes_surprises_without_changing_the_scored_panel() {
        let model = model();
        let original = serde_json::to_value(&model).unwrap();
        let control = model.neutral_reference().unwrap();
        control.validate().unwrap();
        for month in 0..48 {
            assert!(control.factors(17, month).values().all(|v| *v == 1.));
        }
        assert_eq!(model.months, control.months);
        assert_eq!(original, serde_json::to_value(&model).unwrap());
        let mut invalid = model;
        invalid.securities.get_mut("A").unwrap()[0] = 5.;
        assert!(invalid.neutral_reference().is_err());
    }
    #[test]
    fn refuses_extra_mean_returns_nonpositive_and_missing_benchmark() {
        let base = model();
        for bad in [0.0, f64::NAN, 2.0] {
            let mut m = base.clone();
            m.securities.get_mut("A").unwrap()[0] = bad;
            assert!(m.validate().is_err());
        }
        let mut m = base;
        m.securities.remove("VT");
        assert!(m.validate().is_err());
    }

    #[test]
    fn core_rows_are_prefix_stable_and_preserve_paired_security_shocks() {
        let m = model();
        let rows = m.sampled_rows(42, 96);
        assert_eq!(
            rows,
            crate::block_bootstrap::block_bootstrap_indices(42 ^ RESIDUAL_STREAM, 3, 0, 96, 24)
        );
        assert_eq!(&rows[..17], m.sampled_rows(42, 17));
        for (month, row) in rows.iter().enumerate() {
            assert_eq!(m.factors_at(*row), m.factors(42, month));
            if month % 3 != 0 {
                assert_eq!(*row, (rows[month - 1] + 1) % 24);
            }
        }
        let mut legacy = m;
        legacy.method = "empirical-relative-gross-v1".into();
        assert!(
            legacy.validate().is_err(),
            "old model must not silently change its world mapping"
        );
    }
}
