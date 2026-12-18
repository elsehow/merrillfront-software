//! Explicit physical-stock approximation for offline analysis, never evidence admission.
use crate::asset_location::AllocationWeight;
use crate::composition::{CompositionError, FundCoverage, ProjectionRequest, TargetBasis};
use crate::composition_optimizer::OptimizerRequest;
use domain::symbol::Symbol;
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Row {
    pub(crate) group: String,
    pub(crate) amount: Decimal,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ScenarioRequest {
    pub(crate) template: OptimizerRequest,
    /// Rows in consistent units within each fund (values or published weights).
    pub(crate) stock_rows: BTreeMap<Symbol, Vec<Row>>,
    pub(crate) assumptions: Vec<String>,
}

#[derive(Debug, Serialize)]
pub struct Scenario {
    pub(crate) kind: &'static str,
    pub model_request: OptimizerRequest,
    pub assumptions: Vec<String>,
    pub(crate) denominators: BTreeMap<Symbol, Decimal>,
    pub recommendation_eligible: bool,
}

pub fn compile(mut input: ScenarioRequest) -> Result<Scenario, CompositionError> {
    if input.assumptions.is_empty() || !input.template.projection.economic_funds.is_empty() {
        return Err(CompositionError(
            "Explicit stock-only assumptions and no economic ledgers required".into(),
        ));
    }
    let book = &mut input.template.projection.book;
    book.funds.clear();
    book.fund_coverage.clear();
    book.estimated_identity_symbols.clear();
    let mut denominators = BTreeMap::new();
    for (symbol, rows) in input.stock_rows {
        if rows.is_empty() || rows.len() > 100_000 {
            return Err(CompositionError("Invalid scenario row count".into()));
        }
        let mut amounts = BTreeMap::<String, Decimal>::new();
        let mut total = Decimal::ZERO;
        for row in rows {
            if row.group.is_empty()
                || row.amount < Decimal::ZERO
                || row.amount > Decimal::from(10_000_000_000_000_000_u64)
            {
                return Err(CompositionError(
                    "Invalid scenario stock amount or group".into(),
                ));
            }
            total += row.amount;
            *amounts.entry(row.group).or_default() += row.amount;
        }
        if total <= Decimal::ZERO {
            return Err(CompositionError("Empty scenario stock denominator".into()));
        }
        let mut weights = BTreeMap::new();
        let mut sum = Decimal::ZERO;
        let largest = amounts
            .iter()
            .max_by_key(|(_, value)| *value)
            .unwrap()
            .0
            .clone();
        for (group, amount) in amounts {
            let weight = amount / total;
            sum += weight;
            weights.insert(
                group,
                AllocationWeight::new(weight).map_err(|e| CompositionError(e.to_string()))?,
            );
        }
        // Decimal division remainder only; all reported rows were in the denominator.
        let corrected = weights[&largest].value() + Decimal::ONE - sum;
        weights.insert(
            largest,
            AllocationWeight::new(corrected).map_err(|e| CompositionError(e.to_string()))?,
        );
        book.funds.insert(symbol.clone(), weights);
        book.fund_coverage.insert(
            symbol.clone(),
            FundCoverage {
                published_equity_weight: AllocationWeight::new(Decimal::ONE).unwrap(),
                unweighted_equity_rows: 0,
                zero_weight_equity_rows: 0,
                reported_categories: BTreeMap::new(),
            },
        );
        denominators.insert(symbol, total);
    }
    let p: &mut ProjectionRequest = &mut input.template.projection;
    p.target_basis = TargetBasis::PublishedStockOnlyV1;
    p.target_stock_values = None;
    input.template.max_unidentified_weight = None;
    crate::composition_optimizer::prepare(&input.template)?;
    Ok(Scenario {
        kind: "conditional_physical_stock_scenario",
        model_request: input.template,
        assumptions: input.assumptions,
        denominators,
        recommendation_eligible: false,
    })
}
