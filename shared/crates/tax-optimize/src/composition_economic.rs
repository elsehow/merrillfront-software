//! Reviewed, complete fund NAV ledger and separate company sensitivities.
//! Fair value is never used as a derivative's economic exposure. Source import
//! and evidence authority are upstream; hashes bind reviewed facts, not truth.
use crate::composition::CompositionError;
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct EconomicFund {
    pub(crate) source_id: String,
    pub(crate) source_rows: usize,
    /// Complete signed accounting values in a single currency and on one date.
    pub(crate) net_assets: Decimal,
    pub(crate) rows: Vec<EconomicRow>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct EconomicRow {
    pub(crate) row_id: String,
    pub(crate) evidence_id: String,
    pub(crate) nav_value: Decimal,
    pub(crate) exposure: EconomicExposure,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub(crate) enum EconomicExposure {
    Stock {
        company: String,
    },
    Cash,
    Financing,
    Receivable,
    Derivative {
        /// None means unquantified, including derivatives with zero fair value.
        /// A reviewed empty map explicitly asserts zero company sensitivity.
        company_exposure: Option<BTreeMap<String, Decimal>>,
    },
}

#[derive(Debug, Clone)]
pub(crate) struct EconomicWeights {
    pub(crate) companies: BTreeMap<String, Decimal>,
    pub(crate) stock_nav: Decimal,
    pub(crate) total_exposure: Decimal,
}

fn require(ok: bool, message: &str) -> Result<(), CompositionError> {
    if ok {
        Ok(())
    } else {
        Err(CompositionError(message.into()))
    }
}

fn hash(value: &str) -> bool {
    value.len() == 64 && value.bytes().all(|c| c.is_ascii_hexdigit())
}

impl EconomicFund {
    pub(crate) fn weights(&self) -> Result<EconomicWeights, CompositionError> {
        let maximum = Decimal::from(1_000_000_000_000_000_i64);
        require(
            hash(&self.source_id),
            "economic fund source identity required",
        )?;
        require(
            self.net_assets > Decimal::ZERO && self.net_assets <= maximum,
            "invalid economic fund net assets",
        )?;
        require(
            self.source_rows > 0
                && self.source_rows <= 100_000
                && self.rows.len() == self.source_rows,
            "incomplete economic fund ledger",
        )?;
        let mut ids = BTreeSet::new();
        let mut nav = Decimal::ZERO;
        let mut stock_nav = Decimal::ZERO;
        let mut derivatives = Decimal::ZERO;
        let mut gross_exposure = Decimal::ZERO;
        let mut gross_nav = Decimal::ZERO;
        let mut exposure_count = 0usize;
        let mut company_values = BTreeMap::<String, Decimal>::new();
        for row in &self.rows {
            require(
                hash(&row.row_id) && hash(&row.evidence_id) && ids.insert(&row.row_id),
                "missing evidence or duplicate economic row",
            )?;
            require(
                row.nav_value.abs() <= maximum,
                "economic NAV row out of range",
            )?;
            nav += row.nav_value;
            gross_nav += row.nav_value.abs();
            match &row.exposure {
                EconomicExposure::Stock { company } => {
                    require(
                        !company.is_empty() && company.len() <= 2048,
                        "economic stock needs a company",
                    )?;
                    stock_nav += row.nav_value;
                    gross_exposure += row.nav_value.abs();
                    *company_values.entry(company.clone()).or_default() += row.nav_value;
                }
                EconomicExposure::Derivative { company_exposure } => {
                    let values = company_exposure.as_ref().ok_or_else(|| {
                        CompositionError("unquantified derivative company exposure".into())
                    })?;
                    exposure_count += values.len();
                    require(exposure_count <= 100_000, "too many derivative companies")?;
                    for (company, amount) in values {
                        require(
                            !company.is_empty() && company.len() <= 2048 && amount.abs() <= maximum,
                            "invalid derivative company exposure",
                        )?;
                        derivatives += *amount;
                        gross_exposure += amount.abs();
                        *company_values.entry(company.clone()).or_default() += *amount;
                    }
                }
                EconomicExposure::Cash
                | EconomicExposure::Financing
                | EconomicExposure::Receivable => {}
            }
        }
        require(
            nav == self.net_assets,
            "economic NAV ledger does not reconcile",
        )?;
        // Limit gross sensitivity, not net sensitivity: offsetting positions may
        // not hide arbitrarily large coefficients or overflow marked arithmetic.
        require(
            gross_exposure <= self.net_assets * Decimal::from(100)
                && gross_nav <= self.net_assets * Decimal::from(100),
            "economic gross exposure exceeds supported range",
        )?;
        let fraction = |value: Decimal| -> Result<Decimal, CompositionError> {
            let weight = value
                .checked_div(self.net_assets)
                .ok_or_else(|| CompositionError("economic exposure division overflow".into()))?;
            require(
                value == Decimal::ZERO || weight != Decimal::ZERO,
                "economic exposure below supported precision",
            )?;
            Ok(weight)
        };
        let companies = company_values
            .into_iter()
            .map(|(k, v)| Ok((k, fraction(v)?)))
            .collect::<Result<BTreeMap<_, _>, CompositionError>>()?;
        Ok(EconomicWeights {
            companies,
            stock_nav: fraction(stock_nav)?,
            total_exposure: fraction(stock_nav + derivatives)?,
        })
    }
}
