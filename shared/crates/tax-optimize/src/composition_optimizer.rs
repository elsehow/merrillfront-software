//! Company constraints and emitted-trade review for the existing lot optimizer.
//! No competing solver or tax objective. Targets and band dollars are frozen at
//! the pre-trade household value; fees reduce cash, never the target mandate.
use crate::composition::{
    CompositionError, Coverage, MarkedHolding, Projection, ProjectionRequest, project,
};
use domain::AssetClass;
use domain::currency::Currency;
use domain::symbol::Symbol;
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Debug, Clone, Serialize, Deserialize)]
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

#[derive(Debug, Serialize, Deserialize)]
pub struct CompanyModel {
    pub before: Projection,
    pub band_usd: Decimal,
    pub(crate) numerical_tolerance_usd: Decimal,
    pub exposures: BTreeMap<Symbol, BTreeMap<String, Decimal>>,
    pub uncertainty: Option<UncertaintyModel>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct UncertaintyModel {
    pub(crate) maximum_usd: Decimal,
    pub actual_usd: Decimal,
    pub target_usd: Decimal,
    pub instrument_weights: BTreeMap<Symbol, Decimal>,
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

fn require(ok: bool, message: &str) -> Result<(), CompositionError> {
    if ok {
        Ok(())
    } else {
        Err(CompositionError(message.into()))
    }
}

pub fn prepare(request: &OptimizerRequest) -> Result<CompanyModel, CompositionError> {
    require(
        request.projection.schema_version == 2,
        "optimizer requires schema 2",
    )?;
    require(
        request.max_company_drift_weight >= Decimal::ZERO
            && request.max_company_drift_weight <= Decimal::ONE,
        "invalid company drift band",
    )?;
    require(
        request.instruments.len() <= 10_000,
        "too many optimizer instruments",
    )?;
    let before = project(&request.projection)?;
    if let Some(weight) = request.max_unidentified_weight {
        require(
            weight >= Decimal::ZERO && weight <= Decimal::ONE,
            "invalid unidentified exposure budget",
        )?;
    }
    let bounded = request.max_unidentified_weight.is_some();
    require(
        before.portfolio_usd > Currency::zero(),
        "empty optimizer portfolio",
    )?;
    require(
        acceptable(&before, bounded),
        "incomplete company coverage in portfolio or target",
    )?;
    let mut uncertainty = request
        .max_unidentified_weight
        .map(|weight| UncertaintyModel {
            maximum_usd: before.portfolio_usd.amount() * weight,
            actual_usd: before
                .actual_coverage
                .unidentified_published_stock_usd
                .amount(),
            target_usd: before
                .target_coverage
                .unidentified_published_stock_usd
                .amount(),
            instrument_weights: BTreeMap::new(),
        });
    if let Some(bounds) = &uncertainty {
        require(
            bounds.actual_usd <= bounds.maximum_usd && bounds.target_usd <= bounds.maximum_usd,
            "initial unidentified exposure exceeds explicit budget",
        )?;
    }
    for holding in &request.projection.holdings {
        if holding.asset_class != AssetClass::Cash {
            require(
                request.instruments.get(&holding.symbol) == Some(&holding.asset_class),
                "holding classification differs from optimizer instrument",
            )?;
        }
    }
    let mut exposures = BTreeMap::new();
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
        let projected = project(&unit)?;
        require(
            acceptable(&projected, bounded),
            &format!(
                "incomplete company coverage for candidate {}",
                symbol.as_str()
            ),
        )?;
        if let Some(bounds) = &mut uncertainty {
            bounds.instrument_weights.insert(
                symbol.clone(),
                projected
                    .actual_coverage
                    .unidentified_published_stock_usd
                    .amount(),
            );
        }
        exposures.insert(
            symbol.clone(),
            projected
                .companies
                .into_iter()
                .filter(|(_, row)| row.actual_usd != Currency::zero())
                .map(|(company, row)| (company, row.actual_usd.amount()))
                .collect(),
        );
    }
    Ok(CompanyModel {
        band_usd: before.portfolio_usd.amount() * request.max_company_drift_weight,
        numerical_tolerance_usd: Decimal::new(2, 2),
        before,
        exposures,
        uncertainty,
    })
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Trade {
    pub symbol: Symbol,
    /// Positive buy, negative sale. Lot/quantity checks remain in the lot engine.
    pub delta_usd: Decimal,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReviewRequest {
    pub model: OptimizerRequest,
    pub trades: Vec<Trade>,
    pub transaction_cost_usd: Decimal,
}

#[derive(Debug, Serialize, Deserialize)]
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

impl CompanyReview {
    /// Whether `name`, one of the violations, is a company held too little of, and
    /// not one that what is unidentified could put above the limit.
    pub fn too_little(&self, name: &str) -> bool {
        let unknown = (self.uncertainty.as_ref()).map_or(Decimal::ZERO, |u| u.actual_after_usd);
        self.fixed_target_drift_usd.get(name).is_some_and(|drift| {
            *drift < Decimal::ZERO
                && *drift + unknown <= self.band_usd + self.numerical_tolerance_usd
        })
    }
}

#[derive(Debug, Serialize, Deserialize)]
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

pub fn review(request: &ReviewRequest) -> Result<CompanyReview, CompositionError> {
    let model = prepare(&request.model)?;
    let maximum = Decimal::from(1_000_000_000_000_000_i64);
    require(
        request.transaction_cost_usd >= Decimal::ZERO && request.transaction_cost_usd <= maximum,
        "negative or out-of-range transaction cost",
    )?;
    require(request.trades.len() <= 100_000, "too many emitted trades")?;
    require(
        request.trades.iter().all(|t| t.delta_usd.abs() <= maximum),
        "out-of-range emitted trade",
    )?;
    let mut values: BTreeMap<Symbol, Decimal> = BTreeMap::new();
    let mut cash = Decimal::ZERO;
    for holding in &request.model.projection.holdings {
        if holding.asset_class == AssetClass::Cash {
            cash += holding.value_usd.amount();
        } else {
            *values.entry(holding.symbol.clone()).or_default() += holding.value_usd.amount();
        }
    }
    // Apply gross sales first: a same-symbol buy cannot conceal an oversale.
    for trade in request
        .trades
        .iter()
        .filter(|t| t.delta_usd < Decimal::ZERO)
    {
        require(
            request.model.instruments.contains_key(&trade.symbol),
            "unknown sale instrument",
        )?;
        let value = values.entry(trade.symbol.clone()).or_default();
        *value += trade.delta_usd;
        require(
            *value >= Decimal::ZERO,
            "emitted sales exceed marked holdings",
        )?;
        cash -= trade.delta_usd;
    }
    for trade in request
        .trades
        .iter()
        .filter(|t| t.delta_usd >= Decimal::ZERO)
    {
        require(
            request.model.instruments.contains_key(&trade.symbol),
            "unknown buy instrument",
        )?;
        *values.entry(trade.symbol.clone()).or_default() += trade.delta_usd;
        cash -= trade.delta_usd;
    }
    cash -= request.transaction_cost_usd;
    require(cash >= Decimal::ZERO, "emitted trades exhaust cash")?;
    let mut after_request = request.model.projection.clone();
    after_request.holdings = values
        .into_iter()
        .map(|(symbol, value)| MarkedHolding {
            asset_class: request.model.instruments[&symbol],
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
    for company in model.before.companies.keys().chain(after.companies.keys()) {
        let actual = after
            .companies
            .get(company)
            .map_or(Decimal::ZERO, |r| r.actual_usd.amount());
        let target = model
            .before
            .companies
            .get(company)
            .map_or(Decimal::ZERO, |r| r.target_usd.amount());
        drifts.insert(company.clone(), actual - target);
    }
    let actual_unknown = model.uncertainty.as_ref().map_or(Decimal::ZERO, |_| {
        after
            .actual_coverage
            .unidentified_published_stock_usd
            .amount()
    });
    let target_unknown = model
        .uncertainty
        .as_ref()
        .map_or(Decimal::ZERO, |u| u.target_usd);
    let mut violations: Vec<_> = drifts
        .iter()
        .filter(|(_, drift)| {
            **drift - target_unknown < -model.band_usd - model.numerical_tolerance_usd
                || **drift + actual_unknown > model.band_usd + model.numerical_tolerance_usd
        })
        .map(|(company, _)| company.clone())
        .collect();
    let uncertainty = model.uncertainty.map(|u| {
        if actual_unknown > u.maximum_usd + model.numerical_tolerance_usd {
            violations.push("unidentified_exposure_budget".into());
        }
        if actual_unknown.max(target_unknown) > model.band_usd + model.numerical_tolerance_usd {
            violations.push("unidentified_company".into());
        }
        let before_bounds = max_drift_bounds(
            model
                .before
                .companies
                .values()
                .map(|r| r.drift_usd.amount()),
            u.actual_usd,
            u.target_usd,
        );
        let after_bounds = max_drift_bounds(drifts.values().copied(), actual_unknown, u.target_usd);
        UncertaintyReview {
            maximum_usd: u.maximum_usd,
            actual_before_usd: u.actual_usd,
            actual_after_usd: actual_unknown,
            target_usd: u.target_usd,
            company_drift_intervals_usd: drifts
                .iter()
                .map(|(company, drift)| {
                    (
                        company.clone(),
                        [*drift - u.target_usd, *drift + actual_unknown],
                    )
                })
                .collect(),
            before_max_drift_bounds_usd: before_bounds,
            after_max_drift_bounds_usd: after_bounds,
            strict_improvement_certified: after_bounds[1] < before_bounds[0],
        }
    });
    Ok(CompanyReview {
        before: model.before,
        after,
        band_usd: model.band_usd,
        numerical_tolerance_usd: model.numerical_tolerance_usd,
        fixed_target_drift_usd: drifts,
        within_band: violations.is_empty(),
        violations,
        recommendation_eligible: false,
        uncertainty,
    })
}
