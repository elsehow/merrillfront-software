//! The company review of a basket the rule chose. Targets and band dollars are
//! frozen at the pre-trade household value; fees reduce cash, never the target.
use crate::composition::{
    CompositionError, Coverage, MarkedHolding, Projection, ProjectionRequest, project,
};
use domain::AssetClass;
use domain::currency::Currency;
use domain::symbol::Symbol;
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OptimizerRequest {
    pub projection: ProjectionRequest,
    /// Every held or buyable symbol, with explicitly reviewed classification.
    pub(crate) instruments: BTreeMap<Symbol, AssetClass>,
    /// Maximum absolute company drift / PRE-trade household value.
    pub(crate) max_company_drift_weight: Decimal,
    /// Explicit opt-in budget for quantified, unidentified published STOCKS.
    /// None preserves strict complete coverage. Never bounds derivatives by NAV.
    /// (Ignoring a small non-stock share is a separate explicit limit on the
    /// projection request and applies equally to every unit exposure below.)
    #[serde(default)]
    pub(crate) max_unidentified_weight: Option<Decimal>,
}

impl OptimizerRequest {
    /// The furthest one company may stay from its policy target, as a share of
    /// the household's value before the trades.
    pub fn max_company_drift_weight(&self) -> Decimal {
        self.max_company_drift_weight
    }

    /// The class the request states for `symbol`, when it states one.
    pub fn asset_class(&self, symbol: &str) -> Option<AssetClass> {
        self.instruments.get(&Symbol::new(symbol)).copied()
    }
}

fn quantified_stocks(coverage: &Coverage) -> bool {
    coverage.noncompany_usd() == coverage.unidentified_published_stock_usd
        && coverage.legacy_unverified_symbols.is_empty()
        && coverage.unweighted_stock_symbols.is_empty()
        && coverage.estimated_identity_symbols.is_empty()
        && coverage.reported_nonstock_symbols.is_empty()
}

fn acceptable(projection: &Projection, bounded: bool) -> bool {
    if bounded {
        quantified_stocks(&projection.actual_coverage)
            && quantified_stocks(&projection.target_coverage)
    } else {
        projection.complete_coverage
    }
}

fn unidentified(coverage: &Coverage) -> Decimal {
    coverage.unidentified_published_stock_usd.amount()
}

/// The household before the trades, once its holdings and every security it may
/// trade have the company coverage the request asks for.
fn covered(request: &OptimizerRequest) -> Result<Projection, CompositionError> {
    require(
        request.projection.schema_version == 2,
        "optimizer requires schema 2",
    )?;
    require(
        request.instruments.len() <= 10_000,
        "too many optimizer instruments",
    )?;
    let before = project(&request.projection)?;
    let bounded = request.max_unidentified_weight.is_some();
    if let Some(weight) = request.max_unidentified_weight {
        require(
            weight >= Decimal::ZERO && weight <= Decimal::ONE,
            "invalid unidentified exposure budget",
        )?;
    }
    require(
        acceptable(&before, bounded),
        "incomplete company coverage in portfolio or target",
    )?;
    if let Some(weight) = request.max_unidentified_weight {
        let maximum = before.portfolio_usd.amount() * weight;
        require(
            unidentified(&before.actual_coverage) <= maximum
                && unidentified(&before.target_coverage) <= maximum,
            "initial unidentified exposure exceeds explicit budget",
        )?;
    }
    for holding in &request.projection.holdings {
        require(
            holding.asset_class == AssetClass::Cash
                || request.instruments.get(&holding.symbol) == Some(&holding.asset_class),
            "holding classification differs from optimizer instrument",
        )?;
    }
    for (symbol, asset_class) in &request.instruments {
        require(
            *asset_class != AssetClass::Cash,
            "cash is not a tradable instrument",
        )?;
        // A known equity may not bypass coverage by being labelled a bond.
        require(
            *asset_class != AssetClass::Bond
                || (!request.projection.book.funds.contains_key(symbol)
                    && !request.projection.book.direct.contains_key(symbol)),
            "company instrument classified as bond",
        )?;
        let mut unit = request.projection.clone();
        unit.holdings = vec![MarkedHolding {
            symbol: symbol.clone(),
            asset_class: *asset_class,
            value_usd: Currency::new(Decimal::ONE),
        }];
        require(
            acceptable(&project(&unit)?, bounded),
            &format!(
                "incomplete company coverage for candidate {}",
                symbol.as_str()
            ),
        )?;
    }
    Ok(before)
}

fn require(ok: bool, message: &str) -> Result<(), CompositionError> {
    if ok {
        Ok(())
    } else {
        Err(CompositionError(message.into()))
    }
}

#[derive(Debug, Serialize)]
pub struct CompanyReview {
    pub(crate) before: Projection,
    pub after: Projection,
    pub(crate) band_usd: Decimal,
    pub(crate) numerical_tolerance_usd: Decimal,
    pub fixed_target_drift_usd: BTreeMap<String, Decimal>,
    pub violations: Vec<String>,
    pub within_band: bool,
    pub recommendation_eligible: bool,
    pub uncertainty: Option<UncertaintyReview>,
}

#[derive(Debug, Serialize)]
pub struct UncertaintyReview {
    pub(crate) maximum_usd: Decimal,
    pub actual_before_usd: Decimal,
    pub actual_after_usd: Decimal,
    pub target_usd: Decimal,
    pub(crate) company_drift_intervals_usd: BTreeMap<String, [Decimal; 2]>,
    pub before_max_drift_bounds_usd: [Decimal; 2],
    pub after_max_drift_bounds_usd: [Decimal; 2],
    /// True only if AFTER worst case is smaller than BEFORE best-case bound.
    pub strict_improvement_certified: bool,
}

fn max_drift_bounds(
    drifts: impl Iterator<Item = Decimal>,
    actual_unknown: Decimal,
    target_unknown: Decimal,
) -> [Decimal; 2] {
    // Include a company absent from every identified row.
    let mut lower = Decimal::ZERO;
    let mut upper = actual_unknown.max(target_unknown);
    for drift in drifts {
        let lo = drift - target_unknown;
        let hi = drift + actual_unknown;
        lower = lower.max(lo.max(-hi).max(Decimal::ZERO));
        upper = upper.max(lo.abs()).max(hi.abs());
    }
    [lower, upper]
}

/// Review `trades`, each a security and its signed dollars, with their `cost`.
pub fn review(
    request: &OptimizerRequest,
    trades: &[(Symbol, Decimal)],
    cost: Decimal,
) -> Result<CompanyReview, CompositionError> {
    let before = covered(request)?;
    let band = before.portfolio_usd.amount() * request.max_company_drift_weight;
    let tolerance = Decimal::new(2, 2);
    let mut values: BTreeMap<Symbol, Decimal> = BTreeMap::new();
    let mut cash = Decimal::ZERO;
    for holding in &request.projection.holdings {
        if holding.asset_class == AssetClass::Cash {
            cash += holding.value_usd.amount();
        } else {
            *values.entry(holding.symbol.clone()).or_default() += holding.value_usd.amount();
        }
    }
    // Apply gross sales first: a same-symbol buy cannot conceal an oversale.
    for (symbol, delta) in trades.iter().filter(|(_, delta)| *delta < Decimal::ZERO) {
        require(
            request.instruments.contains_key(symbol),
            "unknown sale instrument",
        )?;
        let value = values.entry(symbol.clone()).or_default();
        *value += delta;
        require(
            *value >= Decimal::ZERO,
            "emitted sales exceed marked holdings",
        )?;
        cash -= delta;
    }
    for (symbol, delta) in trades.iter().filter(|(_, delta)| *delta >= Decimal::ZERO) {
        require(
            request.instruments.contains_key(symbol),
            "unknown buy instrument",
        )?;
        *values.entry(symbol.clone()).or_default() += delta;
        cash -= delta;
    }
    cash -= cost;
    require(cash >= Decimal::ZERO, "emitted trades exhaust cash")?;
    let mut after_request = request.projection.clone();
    after_request.holdings = values
        .into_iter()
        .map(|(symbol, value)| MarkedHolding {
            asset_class: request.instruments[&symbol],
            symbol,
            value_usd: Currency::new(value),
        })
        .collect();
    after_request.holdings.push(MarkedHolding {
        symbol: Symbol::new("USD"),
        asset_class: AssetClass::Cash,
        value_usd: Currency::new(cash),
    });
    let after = project(&after_request)?;
    let mut drifts = BTreeMap::new();
    for company in before.companies.keys().chain(after.companies.keys()) {
        let actual = after
            .companies
            .get(company)
            .map_or(Decimal::ZERO, |r| r.actual_usd.amount());
        let target = before
            .companies
            .get(company)
            .map_or(Decimal::ZERO, |r| r.target_usd.amount());
        drifts.insert(company.clone(), actual - target);
    }
    let actual_unknown = unidentified(&after.actual_coverage);
    let target_unknown = unidentified(&before.target_coverage);
    let mut violations: Vec<_> = drifts
        .iter()
        .filter(|(_, drift)| {
            **drift - target_unknown < -band - tolerance
                || **drift + actual_unknown > band + tolerance
        })
        .map(|(company, _)| company.clone())
        .collect();
    let uncertainty = request.max_unidentified_weight.map(|weight| {
        let maximum = before.portfolio_usd.amount() * weight;
        let actual_before = unidentified(&before.actual_coverage);
        if actual_unknown > maximum + tolerance {
            violations.push("unidentified_exposure_budget".into());
        }
        if actual_unknown.max(target_unknown) > band + tolerance {
            violations.push("unidentified_company".into());
        }
        let before_bounds = max_drift_bounds(
            before.companies.values().map(|r| r.drift_usd.amount()),
            actual_before,
            target_unknown,
        );
        let after_bounds =
            max_drift_bounds(drifts.values().copied(), actual_unknown, target_unknown);
        UncertaintyReview {
            maximum_usd: maximum,
            actual_before_usd: actual_before,
            actual_after_usd: actual_unknown,
            target_usd: target_unknown,
            company_drift_intervals_usd: drifts
                .iter()
                .map(|(company, drift)| {
                    (
                        company.clone(),
                        [*drift - target_unknown, *drift + actual_unknown],
                    )
                })
                .collect(),
            before_max_drift_bounds_usd: before_bounds,
            after_max_drift_bounds_usd: after_bounds,
            strict_improvement_certified: after_bounds[1] < before_bounds[0],
        }
    });
    Ok(CompanyReview {
        before,
        after,
        band_usd: band,
        numerical_tolerance_usd: tolerance,
        fixed_target_drift_usd: drifts,
        within_band: violations.is_empty(),
        violations,
        recommendation_eligible: false,
        uncertainty,
    })
}
