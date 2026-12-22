//! Additional fields in the same vendored tables as the bracket loaders.
//! Amounts here are nominal dollars and rates are fractions of one. Every
//! table is a vendored year's (`super::YEARS`), and every cache is kept per
//! year, so no year reads another's figures.

use super::{EngineError, YEARS, published};
use rust_decimal::Decimal;
use serde::{Deserialize, de::DeserializeOwned};
use serde_yaml::Value;
use std::sync::{LazyLock, OnceLock};
use taxes::us::PerFiling;

/// One cache cell for each vendored year.
pub(super) type PerYear<T> = [OnceLock<T>; YEARS.len()];

/// The cell of `table`, a vendored year.
pub(super) fn cell<T>(cells: &'static PerYear<T>, table: i32) -> &'static OnceLock<T> {
    let slot = YEARS
        .iter()
        .position(|y| *y == table)
        .expect("a vendored tax year");
    &cells[slot]
}

pub(super) fn us_documents(table: i32) -> PerFiling<&'static Value> {
    // The annual assessment already supports separate returns. Keep its
    // table here alongside the legacy APIs' joint and single tables.
    static SEPARATE_2025: LazyLock<Value> = LazyLock::new(|| {
        let yaml = include_str!("../../../../../data/tax/us/brackets_separate_2025.yaml");
        serde_yaml::from_str(yaml).expect("vendored US separate tax table is malformed")
    });
    static SEPARATE_2026: LazyLock<Value> = LazyLock::new(|| {
        let yaml = include_str!("../../../../../data/tax/us/brackets_separate_2026.yaml");
        serde_yaml::from_str(yaml).expect("vendored US separate tax table is malformed")
    });
    static SEPARATE_2027: LazyLock<Value> = LazyLock::new(|| {
        let yaml = include_str!("../../../../../data/tax/us/brackets_separate_2027.yaml");
        serde_yaml::from_str(yaml).expect("vendored US separate tax table is malformed")
    });
    match table {
        2025 => PerFiling {
            joint: crate::us::brackets_doc_2025(),
            separate: &SEPARATE_2025,
            other: crate::us::brackets_doc_single_2025(),
        },
        2026 => PerFiling {
            joint: crate::us::brackets_doc_2026(),
            separate: &SEPARATE_2026,
            other: crate::us::brackets_doc_single_2026(),
        },
        _ => PerFiling {
            joint: crate::us::brackets_doc_2027(),
            separate: &SEPARATE_2027,
            other: crate::us::brackets_doc_single_2027(),
        },
    }
}

fn read<T: DeserializeOwned>(doc: &Value, table: i32, name: &str) -> Result<T, EngineError> {
    if doc["base_year"].as_i64() != Some(i64::from(table)) {
        return Err(EngineError::Data(format!(
            "invalid base_year in {name} {table}"
        )));
    }
    T::deserialize(doc).map_err(|e| EngineError::Data(format!("{name} {table}: {e}")))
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
    /// Absent from a year whose sources do not state them all.
    pub retirement_limits: Option<RetirementLimits>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct SeniorDeduction {
    pub amount: u64,
    /// The last year with the deduction, where the year's sources say.
    pub through_year: Option<i32>,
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

pub(super) fn us_common(table: i32) -> Result<&'static UsCommon, EngineError> {
    static COMMON: PerYear<UsCommon> = [const { OnceLock::new() }; YEARS.len()];
    published(cell(&COMMON, table), || {
        read(us_documents(table).joint, table, "US joint")
    })
}

pub(super) fn us_filing(table: i32) -> Result<&'static PerFiling<UsFiling>, EngineError> {
    static FILING: PerYear<PerFiling<UsFiling>> = [const { OnceLock::new() }; YEARS.len()];
    published(cell(&FILING, table), || {
        let docs = us_documents(table);
        Ok(PerFiling {
            joint: read(docs.joint, table, "US joint")?,
            separate: read(docs.separate, table, "US separate")?,
            other: read(docs.other, table, "US single")?,
        })
    })
}

#[derive(Deserialize)]
pub(super) struct CanadaFederal {
    #[serde(flatten)]
    pub part: CanadaPart,
    pub employment_amount: u64,
    /// Absent from a year whose sources do not state it.
    pub rrsp_dollar_limit: Option<u64>,
    pub oas_recovery_threshold: u64,
    pub minimum_tax_exemption: u64,
    /// Absent from a year whose sources do not state it.
    pub instalment_threshold: Option<u64>,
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

pub(super) fn canada(table: i32) -> Result<&'static (CanadaFederal, BritishColumbia), EngineError> {
    static CANADA: PerYear<(CanadaFederal, BritishColumbia)> =
        [const { OnceLock::new() }; YEARS.len()];
    published(cell(&CANADA, table), || {
        Ok((
            read(crate::ca::brackets_doc(table)?, table, "Canadian federal")?,
            read(
                crate::ca::bc::brackets_doc(table)?,
                table,
                "British Columbia",
            )?,
        ))
    })
}
