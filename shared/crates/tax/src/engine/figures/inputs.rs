//! Additional fields in the same vendored tables as the bracket loaders.
//! Amounts here are nominal dollars and rates are fractions of one.

use super::{EngineError, YEAR, published};
use rust_decimal::Decimal;
use serde::{Deserialize, de::DeserializeOwned};
use serde_yaml::Value;
use std::sync::{LazyLock, OnceLock};
use taxes::us::PerFiling;

pub(super) fn us_documents() -> PerFiling<&'static Value> {
    // The annual assessment already supports separate returns. Keep its
    // table here alongside the legacy APIs' joint and single tables.
    static SEPARATE: LazyLock<Value> = LazyLock::new(|| {
        let yaml = include_str!("../../../../../data/tax/us/brackets_separate_2026.yaml");
        serde_yaml::from_str(yaml).expect("vendored US separate tax table is malformed")
    });
    PerFiling {
        joint: crate::us::brackets_doc_2026(),
        separate: &SEPARATE,
        other: crate::us::brackets_doc_single_2026(),
    }
}

fn read<T: DeserializeOwned>(doc: &Value, table: &str) -> Result<T, EngineError> {
    if doc["base_year"].as_i64() != Some(i64::from(YEAR)) {
        return Err(EngineError::Data(format!("invalid base_year in {table}")));
    }
    T::deserialize(doc).map_err(|e| EngineError::Data(format!("{table}: {e}")))
}

#[derive(Deserialize)]
pub(super) struct UsFiling {
    pub aged_deduction: u64,
    pub minimum_tax: UsMinimum,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct UsMinimum {
    pub exemption: u64,
    pub phaseout_start: u64,
    pub breakpoint: u64,
}

#[derive(Deserialize)]
pub(super) struct UsCommon {
    pub minimum_tax_phaseout_rate: Decimal,
    pub senior_deduction: SeniorDeduction,
    pub retirement_limits: RetirementLimits,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct SeniorDeduction {
    pub amount: u64,
    pub through_year: i32,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct RetirementLimits {
    pub deferral: u64,
    pub catch_up: u64,
    pub catch_up_at_60: u64,
    pub roth_catch_up: u64,
    pub ira: u64,
    pub ira_catch_up: u64,
}

pub(super) fn us_common() -> Result<&'static UsCommon, EngineError> {
    static COMMON: OnceLock<UsCommon> = OnceLock::new();
    published(&COMMON, || read(crate::us::brackets_doc_2026(), "US joint"))
}

pub(super) fn us_filing() -> Result<&'static PerFiling<UsFiling>, EngineError> {
    static FILING: OnceLock<PerFiling<UsFiling>> = OnceLock::new();
    published(&FILING, || {
        let docs = us_documents();
        Ok(PerFiling {
            joint: read(docs.joint, "US joint")?,
            separate: read(docs.separate, "US separate")?,
            other: read(docs.other, "US single")?,
        })
    })
}

#[derive(Deserialize)]
pub(super) struct CanadaFederal {
    #[serde(flatten)]
    pub part: CanadaPart,
    pub employment_amount: u64,
    pub rrsp_dollar_limit: u64,
    pub oas_recovery_threshold: u64,
    pub minimum_tax_exemption: u64,
    pub instalment_threshold: u64,
}

#[derive(Deserialize)]
pub(super) struct BritishColumbia {
    #[serde(flatten)]
    pub part: CanadaPart,
    pub tax_reduction: TaperedAmount,
}

#[derive(Deserialize)]
pub(super) struct CanadaPart {
    pub age_amount: TaperedAmount,
    pub pension_amount: u64,
    pub dividend_credit_on_gross_up: DividendCredit,
    pub charitable_credit_mid_rate: Decimal,
    pub charitable_credit_first_tier_threshold: u64,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct TaperedAmount {
    pub amount: u64,
    pub phaseout_start: u64,
    pub phaseout_rate: Decimal,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct DividendCredit {
    pub eligible: Ratio,
    pub non_eligible: Ratio,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Ratio {
    pub numerator: u64,
    pub denominator: u64,
}

pub(super) fn canada() -> Result<&'static (CanadaFederal, BritishColumbia), EngineError> {
    static CANADA: OnceLock<(CanadaFederal, BritishColumbia)> = OnceLock::new();
    published(&CANADA, || {
        Ok((
            read(crate::ca::brackets_doc_2026(), "Canadian federal")?,
            read(crate::ca::bc::brackets_doc_2026(), "British Columbia")?,
        ))
    })
}
