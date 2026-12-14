//! Tax projections supplied by the native tax rewriter before a decision.
//! These are forecasts, never cash debits. Sim stores typed amounts and has no
//! tax-law implementation. Actual payments remain native settlement actions.
use domain::{
    currency::{Currency, USD},
    time::Timestamp,
};

#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct TaxYearProjection {
    pub year: i32,
    pub assessed: Currency<USD>,
    pub prepaid: Currency<USD>,
    /// Full-year withholding, including expected remaining earned income.
    pub withheld: Currency<USD>,
}
impl TaxYearProjection {
    pub fn net_due(&self) -> Currency<USD> {
        self.assessed - self.prepaid - self.withheld
    }
}

#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct SourceCashflows {
    pub source_index: usize,
    pub income: Vec<f64>,
    pub essential: Vec<f64>,
    pub flexible: Vec<f64>,
    pub housing_expenses: std::collections::BTreeMap<String, Vec<f64>>,
}

#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct TaxForecast {
    pub as_of: Timestamp,
    pub cashflows: Option<SourceCashflows>,
    /// Unsettled years in ascending order, through the known planning horizon.
    /// May include the previous year at January's pre-settlement decision.
    /// Revised settled years contain only the additional liability/refund,
    /// followed by the remaining unassessed years.
    pub years: Vec<TaxYearProjection>,
    /// Why a projected nominal year requires the common-unit assessment.
    #[serde(default, skip_serializing_if = "std::collections::BTreeMap::is_empty")]
    pub compatibility: std::collections::BTreeMap<i32, String>,
}

#[derive(Debug, Clone, Default, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct TaxState {
    pub forecast: Option<TaxForecast>,
}

pub struct TaxView<'a> {
    state: &'a TaxState,
}
impl<'a> TaxView<'a> {
    pub fn new(state: &'a TaxState) -> Self {
        Self { state }
    }
    pub fn is_computed(&self) -> bool {
        self.state.forecast.is_some()
    }
    pub fn forecast(&self) -> Option<&'a TaxForecast> {
        self.state.forecast.as_ref()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn default_tax_state_view_is_not_computed() {
        assert!(!TaxView::new(&TaxState::default()).is_computed());
    }
}
