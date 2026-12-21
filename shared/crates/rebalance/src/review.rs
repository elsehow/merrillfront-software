//! The year's income summary, beside the rebalancing rule.
use rust_decimal::Decimal;
use serde::Deserialize;
use serde_json::Value;

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub(crate) enum Review {
    Income(super::review_orders::Income),
}

// The report uses 28 significant digits, half-even. Do not pad exact amounts.
pub(super) fn report_precision(value: Decimal) -> Result<Decimal, String> {
    if value.mantissa().abs() >= 10_i128.pow(28) {
        value
            .round_sf(28)
            .ok_or_else(|| "Report exceeds decimal limits".into())
    } else {
        Ok(value)
    }
}

impl Review {
    pub(crate) fn run(self) -> Result<Value, String> {
        match self {
            Self::Income(income) => income.project(),
        }
    }
}
