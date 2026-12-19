//! The Canadian bracket and personal-amount figures the proved engine's rates
//! are built from (`crate::engine::figures`).
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CaPolicy {
    pub federal: Vec<(Decimal, Decimal)>,
    pub bc: Vec<(Decimal, Decimal)>,
    pub bpa_max: Decimal,
    pub bpa_min: Decimal,
    pub bpa_start: Decimal,
    pub bpa_end: Decimal,
    pub bc_bpa: Decimal,
}
impl CaPolicy {
    pub fn load(year: i32) -> Result<Self, crate::ca::CaTaxError> {
        use crate::ca::{self, bc, federal};
        let f = federal::load_brackets(year)?;
        let b = bc::load_brackets(year)?;
        let bpa = &ca::brackets_doc_2026()["basic_personal_amount"];
        let read = |v: &serde_yaml::Value| {
            v.as_i64()
                .map(Decimal::from)
                .ok_or_else(|| ca::CaTaxError::Malformed("missing personal amount".into()))
        };
        Ok(Self {
            federal: f
                .brackets()
                .iter()
                .map(|b| (b.threshold.amount(), b.marginal_rate.value()))
                .collect(),
            bc: b
                .brackets()
                .iter()
                .map(|b| (b.threshold.amount(), b.marginal_rate.value()))
                .collect(),
            bpa_max: read(&bpa["max"])?,
            bpa_min: read(&bpa["min"])?,
            bpa_start: read(&bpa["phaseout_start"])?,
            bpa_end: read(&bpa["phaseout_end"])?,
            bc_bpa: read(&bc::brackets_doc_2026()["basic_personal_amount"])?,
        })
    }
}
