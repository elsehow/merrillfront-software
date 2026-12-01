//! Explicit physical-stock approximation for offline analysis, never evidence admission.
use crate::asset_location::AllocationWeight;
use crate::composition::{CompositionError, FundCoverage, ProjectionRequest, TargetBasis};
use crate::composition_optimizer::{CompanyReview, OptimizerRequest};
use domain::symbol::Symbol;
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Row {
    pub group: String,
    pub amount: Decimal,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ScenarioRequest {
    pub template: OptimizerRequest,
    /// Rows in consistent units within each fund (values or published weights).
    pub stock_rows: BTreeMap<Symbol, Vec<Row>>,
    pub assumptions: Vec<String>,
}

#[derive(Debug, Serialize)]
pub struct Scenario {
    pub kind: &'static str,
    pub model_request: OptimizerRequest,
    pub assumptions: Vec<String>,
    pub denominators: BTreeMap<Symbol, Decimal>,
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

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SensitivityRequest {
    pub review: CompanyReview,
    /// Assumed maximum error in each GROUP'S drift, in fraction of original portfolio.
    /// These are stress assumptions, not measured error or confidence levels.
    pub drift_error_weights: Vec<Decimal>,
}

#[derive(Debug, Serialize)]
pub struct SensitivityRow {
    pub assumed_drift_error_weight: Decimal,
    pub before_max_absolute_drift_usd: [Decimal; 2],
    pub after_max_absolute_drift_usd: [Decimal; 2],
    pub improvement_survives_assumed_bound: bool,
}

pub fn sensitivity(input: SensitivityRequest) -> Result<Vec<SensitivityRow>, CompositionError> {
    let before = input
        .review
        .before
        .companies
        .values()
        .map(|r| r.drift_usd.amount().abs())
        .max()
        .unwrap_or_default();
    let after = input
        .review
        .fixed_target_drift_usd
        .values()
        .map(|v| v.abs())
        .max()
        .unwrap_or_default();
    if input.drift_error_weights.len() > 100 {
        return Err(CompositionError("Too many sensitivity cases".into()));
    }
    input
        .drift_error_weights
        .into_iter()
        .map(|weight| {
            if weight < Decimal::ZERO || weight > Decimal::ONE {
                return Err(CompositionError("Invalid sensitivity weight".into()));
            }
            let error = weight * input.review.before.portfolio_usd.amount();
            let b = [(before - error).max(Decimal::ZERO), before + error];
            let a = [(after - error).max(Decimal::ZERO), after + error];
            Ok(SensitivityRow {
                assumed_drift_error_weight: weight,
                before_max_absolute_drift_usd: b,
                after_max_absolute_drift_usd: a,
                improvement_survives_assumed_bound: a[1] < b[0],
            })
        })
        .collect()
}

/// Diagnostics of a complete provider-priced basket, not NAV evidence admission.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BasketRow {
    pub category: String,
    pub market_value_usd: Decimal,
    pub notional_value_usd: Decimal,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BasketRequest {
    pub rows: Vec<BasketRow>,
    pub position_before_usd: Decimal,
    pub position_after_usd: Decimal,
    #[serde(default)]
    pub assume_fx_has_no_company_equity_exposure: bool,
}

#[derive(Debug, Serialize)]
pub struct BasketDiagnostic {
    pub kind: &'static str,
    pub provider_market_value_sum_usd: Decimal,
    pub stock_market_value_usd: Decimal,
    pub nonstock_net_market_value_usd: Decimal,
    pub gross_futures_notional_usd: Decimal,
    pub conditional_max_company_correction_weight: Decimal,
    pub conditional_correction_before_usd: Decimal,
    pub conditional_correction_after_usd: Decimal,
    pub recommendation_eligible: bool,
    pub assumptions: Vec<&'static str>,
}

pub fn basket_diagnostic(input: BasketRequest) -> Result<BasketDiagnostic, CompositionError> {
    let limit = Decimal::from(10_000_000_000_000_000_u64);
    if input.rows.is_empty()
        || input.rows.len() > 100_000
        || input.position_before_usd < Decimal::ZERO
        || input.position_before_usd > limit
        || input.position_after_usd < Decimal::ZERO
        || input.position_after_usd > limit
    {
        return Err(CompositionError("Invalid basket size or position".into()));
    }
    let (mut total, mut stocks, mut futures) = (Decimal::ZERO, Decimal::ZERO, Decimal::ZERO);
    for row in input.rows {
        if row.market_value_usd.abs() > limit || row.notional_value_usd.abs() > limit {
            return Err(CompositionError("Oversized provider basket amount".into()));
        }
        total += row.market_value_usd;
        match row.category.as_str() {
            "Equity"
                if row.market_value_usd >= Decimal::ZERO
                    && row.notional_value_usd == row.market_value_usd =>
            {
                stocks += row.market_value_usd;
            }
            "Futures" => futures += row.notional_value_usd.abs(),
            "FX" if input.assume_fx_has_no_company_equity_exposure => {}
            "Cash" | "Money Market" | "Cash Collateral and Margins"
                if row.notional_value_usd == row.market_value_usd => {}
            _ => {
                return Err(CompositionError(
                    "Unsupported basket category or non-stock-like notional".into(),
                ));
            }
        }
    }
    if total < Decimal::ONE || stocks <= Decimal::ZERO {
        return Err(CompositionError(
            "Positive stock basket and denominator of at least one dollar required".into(),
        ));
    }
    let nonstock = total - stocks;
    // For any group, its stock share is <= 1. The normalization correction
    // is bounded by |M-S|/M and the linear futures correction by gross N/M.
    let correction = (nonstock.abs() + futures) / total;
    if correction > Decimal::from(100) {
        return Err(CompositionError("Unsupported basket leverage".into()));
    }
    Ok(BasketDiagnostic {
        kind: "conditional_provider_basket_diagnostic",
        provider_market_value_sum_usd: total,
        stock_market_value_usd: stocks,
        nonstock_net_market_value_usd: nonstock,
        gross_futures_notional_usd: futures,
        conditional_max_company_correction_weight: correction,
        conditional_correction_before_usd: correction * input.position_before_usd,
        conditional_correction_after_usd: correction * input.position_after_usd,
        recommendation_eligible: false,
        assumptions: vec![
            "Complete USD provider basket; market-value sum is a proxy denominator, not verified NAV.",
            "Equities are long-only; cash and money-market rows have no company-equity exposure.",
            "Any FX rows require the explicit assumption of no direct company-equity exposure; currency risk is not bounded.",
            "Futures are linear index exposures with nonnegative constituent weights summing to one; reported gross notional bounds their company exposure.",
            "No bound on omitted rows, identity errors, price/NAV differences, stale dates or other funds is established.",
            "Correction is relative to stocks normalized by their market-value sum; published rounded weights may differ.",
        ],
    })
}
