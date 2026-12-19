//! The arithmetic the bridge's requests and the loss accounts share: the
//! Canadian loss bank, the US loss cap, and the
//! statutory schedules the proved engine's figures are built from
//! (`crate::engine::figures`). No tax figure anything reports comes from
//! here: those are the proved engine's (`crate::engine`, and
//! `crate::engine::trial` for a planner's dry run of a year).
use crate::arithmetic::Scalar;
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};

pub fn ca_loss_bank<S: Scalar>(included: S, bank: S) -> (S, S) {
    (
        (included.clone() - bank.clone()).positive(),
        (bank - included).positive(),
    )
}

pub fn loss_cap(filing: crate::us::federal::FilingStatus) -> Decimal {
    Decimal::from(
        if filing == crate::us::federal::FilingStatus::MarriedSeparate {
            1500
        } else {
            3000
        },
    )
}
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CaPolicy {
    pub federal: Vec<(Decimal, Decimal)>,
    pub bc: Vec<(Decimal, Decimal)>,
    pub inclusion: Decimal,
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
            inclusion: ca::cap_gains::inclusion_rate(year)?,
            bpa_max: read(&bpa["max"])?,
            bpa_min: read(&bpa["min"])?,
            bpa_start: read(&bpa["phaseout_start"])?,
            bpa_end: read(&bpa["phaseout_end"])?,
            bc_bpa: read(&bc::brackets_doc_2026()["basic_personal_amount"])?,
        })
    }
}
