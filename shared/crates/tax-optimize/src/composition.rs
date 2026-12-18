//! Offline marked-balance company projection. No prices, lots, or execution.
//!
//! Reported source categories are diagnostics, NOT audited NAV/derivative delta
//! accounting. A stock-only target conditions on ALL published stock weights;
//! it never rescales just the successfully identified stocks. Actual holdings
//! keep their published weights unless the request states an explicit limit
//! (`max_ignored_fund_weight`): a fund whose share outside its published,
//! weighted stocks is within that limit is then compared stock-for-stock, and
//! every such normalization is reported in `Coverage::normalized_funds`.
//! Nothing is normalized silently, and a fund above the limit never is.
//! A provider's cash, money-market and collateral rows are read as one net
//! category there: a cash payable covered by the fund's own cash equivalents
//! is not financing, while a net payable or any other negative category is.

use crate::asset_location::{AllocationWeight, TargetAllocation};
use domain::AssetClass;
use domain::currency::{Currency, USD};
use domain::symbol::Symbol;
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TargetBasis {
    #[default]
    PublishedFund,
    PublishedStockOnlyV1,
    ReportedStockMarketValuesV1,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReportedCategory {
    pub reported_weight: Decimal,
    pub(crate) rows: u64,
    pub(crate) unweighted_rows: u64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FundCoverage {
    /// Includes published stocks with unknown company identity.
    pub published_equity_weight: AllocationWeight,
    pub unweighted_equity_rows: u64,
    pub(crate) zero_weight_equity_rows: u64,
    pub reported_categories: BTreeMap<String, ReportedCategory>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CompositionBook {
    pub funds: BTreeMap<Symbol, BTreeMap<String, AllocationWeight>>,
    pub direct: BTreeMap<Symbol, String>,
    /// Schema 1 packets can omit facts that were not collected at the time.
    #[serde(default)]
    pub fund_coverage: BTreeMap<Symbol, FundCoverage>,
    #[serde(default)]
    pub estimated_identity_symbols: BTreeSet<Symbol>,
}

/// Already-marked USD balances, not another lot ledger. Asset classes describe
/// the caller's instrument sleeves, not a look-through cash/derivative ledger.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MarkedHolding {
    pub symbol: Symbol,
    pub asset_class: AssetClass,
    pub value_usd: Currency<USD>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProjectionRequest {
    /// Reviewed signed NAV and company exposure ledgers, disjoint from legacy funds.
    #[serde(default)]
    pub(crate) economic_funds: BTreeMap<Symbol, crate::composition_economic::EconomicFund>,
    pub schema_version: u32,
    pub(crate) composition_id: String,
    pub book: CompositionBook,
    pub target_fund: Symbol,
    #[serde(default)]
    pub target_basis: TargetBasis,
    pub allocation: TargetAllocation,
    pub holdings: Vec<MarkedHolding>,
    /// Optional, complete provider stock-value table for the target ONLY.
    /// Actual fund exposures always use their original published weights.
    #[serde(default)]
    pub(crate) target_stock_values: Option<StockValueTarget>,
    /// Explicit owner limit on the share of a fund outside its published,
    /// weighted stocks (reserves, derivatives, stock rows with no weight) that
    /// may be ignored. Within it a HELD fund is normalized to 100% stocks and
    /// weightless stock rows in a held fund or stock-only target are tolerated.
    /// None (the default) keeps actual weights unscaled and every gap flagged.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_ignored_fund_weight: Option<Decimal>,
    /// Held equity instruments the owner explicitly accepts as having no usable
    /// source. Their whole marked value counts as unidentified stock, so it is
    /// admitted only under an explicit unidentified-stock budget. Any other
    /// unsourced holding remains a missing source.
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    pub(crate) unsourced_as_unidentified: BTreeSet<Symbol>,
}

/// One fund compared on its published, weighted stocks alone under the
/// request's explicit limit. A disclosed approximation, not company coverage
/// of the ignored rows: their exposure is assumed to follow the fund's stocks.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct NormalizedFund {
    pub published_stock_weight: Decimal,
    /// The larger of the complement of the published stock weight and the
    /// reported non-stock weight: cash-like categories as one net amount, every
    /// other category in full, so offsetting exposures cannot hide.
    pub ignored_weight: Decimal,
    /// Marked dollars of a held fund outside its published stock basis (zero
    /// for a stock-only target, which holds no dollars outside that basis).
    pub ignored_usd: Currency<USD>,
    pub nonstock_rows: u64,
    /// Stock rows published without a weight. Their combined weight cannot
    /// exceed `ignored_weight`.
    pub unweighted_stock_rows: u64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct StockValueTarget {
    pub(crate) source_rows: usize,
    pub(crate) rows: Vec<StockValueRow>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct StockValueRow {
    pub(crate) row_id: String,
    pub(crate) company: Option<String>,
    pub(crate) market_value: Option<Decimal>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DriftRow {
    pub actual_usd: Currency<USD>,
    pub target_usd: Currency<USD>,
    pub drift_usd: Currency<USD>,
    /// Fraction of total portfolio value, not just the marked equity sleeve.
    pub drift_weight: Option<Decimal>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Coverage {
    /// Known signed cash/financing/derivative fair value; not an unresolved gap.
    #[serde(default = "Currency::zero")]
    pub reviewed_noncompany_nav_usd: Currency<USD>,
    /// Company sensitivity beyond physical stock NAV, distinct from fair value.
    #[serde(default = "Currency::zero")]
    pub derivative_company_exposure_usd: Currency<USD>,
    pub mapped_company_usd: Currency<USD>,
    pub unidentified_published_stock_usd: Currency<USD>,
    /// Complement of the published stock total. Not an inferred cash balance,
    /// missing-stock estimate, or derivative exposure allocation.
    pub outside_published_stock_basis_usd: Currency<USD>,
    pub missing_source_usd: Currency<USD>,
    pub legacy_unclassified_usd: Currency<USD>,
    pub legacy_unverified_symbols: BTreeSet<Symbol>,
    /// Finite-decimal allocation residue assigned deterministically to the
    /// largest mapped weight (lexicographically last company on a tie).
    pub(crate) arithmetic_rounding_adjustment_usd: Currency<USD>,
    /// Unquantified source gaps survive normalization, even if no dollar gap.
    pub unweighted_stock_symbols: BTreeSet<Symbol>,
    pub estimated_identity_symbols: BTreeSet<Symbol>,
    /// Non-stock source rows may imply unsupported exposures even at zero net
    /// percentage (offsetting reserves/derivatives are not company coverage).
    pub reported_nonstock_symbols: BTreeSet<Symbol>,
    /// Funds compared on their published, weighted stocks under an explicit limit.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub normalized_funds: BTreeMap<Symbol, NormalizedFund>,
    /// Holdings explicitly accepted without a source; their dollars are part of
    /// `unidentified_published_stock_usd`, not a missing source.
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    pub unsourced_symbols: BTreeSet<Symbol>,
}

impl Default for Coverage {
    fn default() -> Self {
        Self {
            reviewed_noncompany_nav_usd: Currency::zero(),
            derivative_company_exposure_usd: Currency::zero(),
            mapped_company_usd: Currency::zero(),
            unidentified_published_stock_usd: Currency::zero(),
            outside_published_stock_basis_usd: Currency::zero(),
            missing_source_usd: Currency::zero(),
            legacy_unclassified_usd: Currency::zero(),
            legacy_unverified_symbols: BTreeSet::new(),
            arithmetic_rounding_adjustment_usd: Currency::zero(),
            unweighted_stock_symbols: BTreeSet::new(),
            estimated_identity_symbols: BTreeSet::new(),
            reported_nonstock_symbols: BTreeSet::new(),
            normalized_funds: BTreeMap::new(),
            unsourced_symbols: BTreeSet::new(),
        }
    }
}

impl Coverage {
    pub fn noncompany_usd(&self) -> Currency<USD> {
        self.unidentified_published_stock_usd
            + self.outside_published_stock_basis_usd
            + self.missing_source_usd
            + self.legacy_unclassified_usd
    }

    pub(crate) fn complete_published_stocks(&self) -> bool {
        self.unidentified_published_stock_usd == Currency::zero()
            && self.missing_source_usd == Currency::zero()
            && self.legacy_unclassified_usd == Currency::zero()
            && self.legacy_unverified_symbols.is_empty()
            && self.unweighted_stock_symbols.is_empty()
            && self.estimated_identity_symbols.is_empty()
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Projection {
    pub(crate) schema_version: u32,
    pub(crate) composition_id: String,
    pub(crate) target_fund: Symbol,
    pub(crate) target_basis: TargetBasis,
    /// Exact source-weight or source-market-value denominator (per target_basis);
    /// actual weights are untouched. None means the original published fund basis.
    pub target_stock_denominator: Option<Decimal>,
    pub portfolio_usd: Currency<USD>,
    pub companies: BTreeMap<String, DriftRow>,
    /// Marked instrument sleeves, NOT economic look-through asset allocation.
    pub equity: DriftRow,
    pub bonds: DriftRow,
    pub cash: DriftRow,
    pub actual_coverage: Coverage,
    pub target_coverage: Coverage,
    /// Legacy aliases for total NONCOMPANY dollars, not solely missing stocks.
    pub unresolved_actual_usd: Currency<USD>,
    pub unresolved_target_usd: Currency<USD>,
    pub(crate) unresolved_symbols: BTreeSet<Symbol>,
    pub complete_published_stock_coverage: bool,
    /// Full company mapping only. Neither completeness flag is model validation.
    pub complete_coverage: bool,
}

#[derive(Debug, thiserror::Error)]
#[error("Invalid composition projection: {0}")]
pub struct CompositionError(pub(crate) String);

fn require(ok: bool, reason: &str) -> Result<(), CompositionError> {
    if ok {
        Ok(())
    } else {
        Err(CompositionError(reason.into()))
    }
}

fn row(actual: Currency<USD>, target: Currency<USD>, total: Currency<USD>) -> DriftRow {
    let drift = actual - target;
    DriftRow {
        actual_usd: actual,
        target_usd: target,
        drift_usd: drift,
        drift_weight: if total.amount() > Decimal::ZERO {
            Some(drift.amount() / total.amount())
        } else {
            None
        },
    }
}

impl CompositionBook {
    pub(crate) fn validate(&self) -> Result<(), CompositionError> {
        for (symbol, weights) in &self.funds {
            require(!symbol.as_str().is_empty(), "empty fund symbol")?;
            require(
                !self.direct.contains_key(symbol),
                "symbol is both a fund and direct stock",
            )?;
            require(
                weights.keys().all(|s| !s.is_empty()),
                "empty company identity",
            )?;
            let mapped: Decimal = weights.values().map(|w| w.value()).sum();
            require(mapped <= Decimal::ONE, "fund company weights exceed one")?;
            if let Some(facts) = self.fund_coverage.get(symbol) {
                require(
                    mapped <= facts.published_equity_weight.value(),
                    "mapped weights exceed published stocks",
                )?;
                require(
                    facts
                        .reported_categories
                        .values()
                        .all(|c| c.unweighted_rows <= c.rows),
                    "invalid reported category counts",
                )?;
            }
        }
        require(
            self.fund_coverage
                .keys()
                .all(|s| self.funds.contains_key(s)),
            "coverage for absent fund",
        )?;
        require(
            self.estimated_identity_symbols
                .iter()
                .all(|s| self.funds.contains_key(s) || self.direct.contains_key(s)),
            "estimate for absent security",
        )?;
        require(
            self.direct
                .iter()
                .all(|(s, c)| !s.as_str().is_empty() && !c.is_empty()),
            "empty direct security or company identity",
        )
    }

    fn add(
        &self,
        symbol: &Symbol,
        value: Currency<USD>,
        denominator: Option<Decimal>,
        tolerate_unweighted: bool,
        companies: &mut BTreeMap<String, Currency<USD>>,
        coverage: &mut Coverage,
    ) {
        if value == Currency::zero() {
            return;
        }
        if self.estimated_identity_symbols.contains(symbol) {
            coverage.estimated_identity_symbols.insert(symbol.clone());
        }
        if let Some(weights) = self.funds.get(symbol) {
            let mut mapped = Currency::zero();
            let divisor = denominator.unwrap_or(Decimal::ONE);
            for (company, weight) in weights {
                let dollars = Currency::new(value.amount() * weight.value() / divisor);
                let entry = companies.entry(company.clone()).or_insert(Currency::zero());
                *entry = *entry + dollars;
                mapped = mapped + dollars;
            }
            let matched_weight: Decimal = weights.values().map(|w| w.value()).sum();
            let expected = Currency::new(value.amount() * matched_weight / divisor);
            let adjustment = expected - mapped;
            if let Some((company, _)) = weights.iter().max_by_key(|(_, w)| w.value()) {
                let entry = companies
                    .get_mut(company)
                    .expect("mapped company inserted above");
                *entry = *entry + adjustment;
            }
            mapped = expected;
            coverage.arithmetic_rounding_adjustment_usd =
                coverage.arithmetic_rounding_adjustment_usd + adjustment;
            coverage.mapped_company_usd = coverage.mapped_company_usd + mapped;
            if let Some(facts) = self.fund_coverage.get(symbol) {
                let published = if denominator.is_some() {
                    value
                } else {
                    value * facts.published_equity_weight.value()
                };
                coverage.unidentified_published_stock_usd =
                    coverage.unidentified_published_stock_usd + published - mapped;
                coverage.outside_published_stock_basis_usd =
                    coverage.outside_published_stock_basis_usd + value - published;
                if denominator.is_none() && facts.reported_categories.values().any(|c| c.rows > 0) {
                    coverage.reported_nonstock_symbols.insert(symbol.clone());
                }
                if facts.unweighted_equity_rows > 0 && !tolerate_unweighted {
                    coverage.unweighted_stock_symbols.insert(symbol.clone());
                }
            } else {
                coverage.legacy_unclassified_usd =
                    coverage.legacy_unclassified_usd + value - mapped;
                coverage.legacy_unverified_symbols.insert(symbol.clone());
            }
        } else if let Some(company) = self.direct.get(symbol) {
            let entry = companies.entry(company.clone()).or_insert(Currency::zero());
            *entry = *entry + value;
            coverage.mapped_company_usd = coverage.mapped_company_usd + value;
        } else {
            coverage.missing_source_usd = coverage.missing_source_usd + value;
        }
    }
}

/// Provider categories that hold cash or its equivalents. They carry no
/// company exposure whatever their sign, and a provider can report a payable
/// for unsettled trades as negative cash beside the money-market position
/// that will pay it, so they are read as one net category.
const CASH_LIKE: [&str; 3] = [
    "provider:Cash",
    "provider:Money Market",
    "provider:Cash Collateral and Margins",
];

/// The share of a fund that normalizing its published stocks would ignore, and
/// its reported non-stock row count. None when the source facts cannot support
/// that: no published stocks, stocks above 100%, a negative weight outside the
/// cash-like categories (financing or short exposure), or cash-like categories
/// that are negative in total or mix a negative weight with a weightless row.
/// Every other category counts in full, so offsetting exposures cannot hide.
/// With the total outside stocks nonnegative, weightless stock rows lie inside
/// the complement of the published stock weight.
fn ignorable_share(facts: &FundCoverage) -> Option<(Decimal, u64)> {
    let published = facts.published_equity_weight.value();
    if published <= Decimal::ZERO || published > Decimal::ONE {
        return None;
    }
    let (mut gross, mut cash) = (Decimal::ZERO, Decimal::ZERO);
    let (mut rows, mut payable, mut weightless_cash) = (0, false, false);
    for (name, category) in &facts.reported_categories {
        rows += category.rows;
        if CASH_LIKE.contains(&name.as_str()) {
            cash += category.reported_weight;
            payable |= category.reported_weight < Decimal::ZERO;
            weightless_cash |= category.unweighted_rows > 0;
        } else if category.reported_weight < Decimal::ZERO {
            return None;
        } else {
            gross += category.reported_weight;
        }
    }
    if cash < Decimal::ZERO || (payable && weightless_cash) {
        return None;
    }
    Some(((Decimal::ONE - published).max(gross + cash), rows))
}

impl NormalizedFund {
    fn ignores_something(&self) -> bool {
        self.ignored_weight > Decimal::ZERO
            || self.nonstock_rows > 0
            || self.unweighted_stock_rows > 0
    }
}

/// The fund's normalization record when the request states a limit and the
/// fund's ignorable share is within it; dollars are filled in by the caller.
fn within_limit(
    request: &ProjectionRequest,
    facts: Option<&FundCoverage>,
) -> Option<NormalizedFund> {
    let limit = request.max_ignored_fund_weight?;
    let facts = facts?;
    let (ignored_weight, nonstock_rows) = ignorable_share(facts)?;
    (ignored_weight <= limit).then(|| NormalizedFund {
        published_stock_weight: facts.published_equity_weight.value(),
        ignored_weight,
        ignored_usd: Currency::zero(),
        nonstock_rows,
        unweighted_stock_rows: facts.unweighted_equity_rows,
    })
}

fn stock_value_denominator(values: &StockValueTarget) -> Result<Decimal, CompositionError> {
    require(
        values.source_rows > 0
            && values.source_rows <= 100_000
            && values.rows.len() == values.source_rows,
        "incomplete or oversized target value table",
    )?;
    let mut ids = BTreeSet::new();
    let mut total = Decimal::ZERO;
    for row in &values.rows {
        require(
            row.row_id.len() == 64
                && row.row_id.bytes().all(|c| c.is_ascii_hexdigit())
                && ids.insert(&row.row_id),
            "invalid or duplicate target value row",
        )?;
        require(
            row.company.as_ref().is_none_or(|id| !id.is_empty()),
            "empty target company",
        )?;
        let value = row
            .market_value
            .ok_or_else(|| CompositionError("missing target stock market value".into()))?;
        require(
            value >= Decimal::ZERO && value <= Decimal::from(1_000_000_000_000_000_i64),
            "negative or out-of-range target stock market value",
        )?;
        total += value;
    }
    require(
        total > Decimal::ZERO,
        "zero target stock market value denominator",
    )?;
    Ok(total)
}

fn add_stock_value_target(
    values: &StockValueTarget,
    denominator: Decimal,
    equity: Currency<USD>,
    target: &mut BTreeMap<String, Currency<USD>>,
    coverage: &mut Coverage,
) -> Result<(), CompositionError> {
    let mut company_values: BTreeMap<String, Decimal> = BTreeMap::new();
    for row in &values.rows {
        if let Some(company) = &row.company {
            *company_values.entry(company.clone()).or_default() +=
                row.market_value.expect("validated value");
        }
    }
    let unmatched: Decimal = values
        .rows
        .iter()
        .filter(|r| r.company.is_none())
        .map(|r| r.market_value.expect("validated value"))
        .sum();
    let unknown = Currency::new(equity.amount() * (unmatched / denominator));
    require(
        unknown >= Currency::zero() && unknown <= equity,
        "target unknown exposure is outside allocation",
    )?;
    require(
        unmatched == Decimal::ZERO || equity == Currency::zero() || unknown > Currency::zero(),
        "unidentified target exposure cannot be represented at native precision",
    )?;
    let expected = equity - unknown;
    let mut mapped = Currency::zero();
    for (company, value) in &company_values {
        let dollars = Currency::new(equity.amount() * (*value / denominator));
        target.insert(company.clone(), dollars);
        mapped = mapped + dollars;
    }
    let adjustment = expected - mapped;
    if let Some((company, _)) = company_values.iter().max_by_key(|(_, v)| **v) {
        let entry = target.get_mut(company).expect("target inserted");
        *entry = *entry + adjustment;
    }
    coverage.mapped_company_usd = expected;
    coverage.unidentified_published_stock_usd = unknown;
    coverage.arithmetic_rounding_adjustment_usd = adjustment;
    Ok(())
}

pub fn project(request: &ProjectionRequest) -> Result<Projection, CompositionError> {
    require(
        matches!(request.schema_version, 1 | 2),
        "unsupported schema",
    )?;
    require(
        request.schema_version == 2 || request.target_basis == TargetBasis::PublishedFund,
        "stock-only target requires schema 2",
    )?;
    require(
        request.composition_id.len() == 64
            && request
                .composition_id
                .bytes()
                .all(|b| b.is_ascii_hexdigit()),
        "composition content identity required",
    )?;
    request.book.validate()?;
    require(
        request.economic_funds.len() <= 10_000,
        "too many economic funds",
    )?;
    require(
        request.economic_funds.is_empty() || request.schema_version == 2,
        "economic funds require schema 2",
    )?;
    let mut economic_weights = BTreeMap::new();
    for (symbol, fund) in &request.economic_funds {
        require(
            !symbol.as_str().is_empty()
                && !request.book.funds.contains_key(symbol)
                && !request.book.direct.contains_key(symbol)
                && symbol != &request.target_fund,
            "economic fund must be distinct from legacy sources and target",
        )?;
        economic_weights.insert(symbol.clone(), fund.weights()?);
    }
    if request.schema_version == 2 {
        require(
            request.book.fund_coverage.len() == request.book.funds.len(),
            "schema 2 requires coverage for every fund",
        )?;
    }
    request
        .allocation
        .clone()
        .validated()
        .map_err(|e| CompositionError(e.to_string()))?;
    require(
        request.allocation.reit == AllocationWeight::zero(),
        "VT equity policy includes REITs; a separate REIT target is unsupported",
    )?;
    require(
        request.book.funds.contains_key(&request.target_fund),
        "missing target fund",
    )?;
    require(
        request.holdings.len() <= 100_000,
        "too many marked holdings",
    )?;
    require(
        request.holdings.iter().all(|h| {
            !h.symbol.as_str().is_empty()
                && h.value_usd >= Currency::zero()
                && h.value_usd.amount() <= Decimal::from(1_000_000_000_000_000_i64)
        }),
        "negative, unnamed or out-of-range holding",
    )?;
    require(
        request.target_stock_values.is_none()
            || request.target_basis == TargetBasis::ReportedStockMarketValuesV1,
        "target stock values require an explicit matching target basis",
    )?;
    require(
        request.unsourced_as_unidentified.is_empty() || request.schema_version == 2,
        "accepted unsourced holdings require schema 2",
    )?;
    require(
        request.unsourced_as_unidentified.iter().all(|symbol| {
            !request.book.funds.contains_key(symbol)
                && !request.book.direct.contains_key(symbol)
                && !request.economic_funds.contains_key(symbol)
                && symbol != &request.target_fund
        }),
        "an accepted unsourced holding has a source or is the target",
    )?;
    if let Some(limit) = request.max_ignored_fund_weight {
        require(
            request.schema_version == 2,
            "non-stock rescaling requires schema 2",
        )?;
        require(
            limit >= Decimal::ZERO && limit < Decimal::ONE,
            "invalid non-stock rescaling limit",
        )?;
    }
    let denominator = match request.target_basis {
        TargetBasis::ReportedStockMarketValuesV1 => Some(stock_value_denominator(
            request
                .target_stock_values
                .as_ref()
                .ok_or_else(|| CompositionError("missing target stock value table".into()))?,
        )?),
        TargetBasis::PublishedFund => None,
        TargetBasis::PublishedStockOnlyV1 => {
            let facts = request
                .book
                .fund_coverage
                .get(&request.target_fund)
                .ok_or_else(|| {
                    CompositionError("stock-only target needs source coverage".into())
                })?;
            require(
                facts.published_equity_weight.value() > Decimal::ZERO,
                "zero stock denominator",
            )?;
            Some(facts.published_equity_weight.value())
        }
    };
    let total = request
        .holdings
        .iter()
        .fold(Currency::zero(), |v, h| v + h.value_usd);
    let mut actual = BTreeMap::new();
    let mut target = BTreeMap::new();
    let (mut equity, mut bonds, mut cash) = (Currency::zero(), Currency::zero(), Currency::zero());
    let mut actual_coverage = Coverage::default();
    let mut target_coverage = Coverage::default();
    let mut unresolved_symbols = BTreeSet::new();
    for holding in &request.holdings {
        match holding.asset_class {
            AssetClass::Bond => bonds = bonds + holding.value_usd,
            AssetClass::Cash => cash = cash + holding.value_usd,
            AssetClass::Equity | AssetClass::Reit => {
                equity = equity + holding.value_usd;
                let before = actual_coverage.noncompany_usd();
                if request.unsourced_as_unidentified.contains(&holding.symbol) {
                    // The owner accepted this instrument without a source: all of
                    // it is unknown stock, bounded only by the explicit budget.
                    actual_coverage.unidentified_published_stock_usd =
                        actual_coverage.unidentified_published_stock_usd + holding.value_usd;
                    if holding.value_usd != Currency::zero() {
                        actual_coverage
                            .unsourced_symbols
                            .insert(holding.symbol.clone());
                    }
                } else if let Some(weights) = economic_weights.get(&holding.symbol) {
                    let value = holding.value_usd;
                    let mut mapped = Currency::zero();
                    for (company, weight) in &weights.companies {
                        let dollars = value * *weight;
                        let entry = actual.entry(company.clone()).or_insert(Currency::zero());
                        *entry = *entry + dollars;
                        mapped = mapped + dollars;
                    }
                    let expected = value * weights.total_exposure;
                    let adjustment = expected - mapped;
                    if let Some((company, _)) =
                        weights.companies.iter().max_by_key(|(_, w)| w.abs())
                    {
                        let entry = actual.get_mut(company).expect("economic company inserted");
                        *entry = *entry + adjustment;
                    }
                    let stock = value * weights.stock_nav;
                    actual_coverage.arithmetic_rounding_adjustment_usd =
                        actual_coverage.arithmetic_rounding_adjustment_usd + adjustment;
                    actual_coverage.mapped_company_usd = actual_coverage.mapped_company_usd + stock;
                    actual_coverage.reviewed_noncompany_nav_usd =
                        actual_coverage.reviewed_noncompany_nav_usd + value - stock;
                    actual_coverage.derivative_company_exposure_usd =
                        actual_coverage.derivative_company_exposure_usd + expected - stock;
                } else {
                    // Within the owner's explicit limit, compare this fund's
                    // published stocks stock-for-stock and record the rescale.
                    let facts = request.book.fund_coverage.get(&holding.symbol);
                    let normalized = within_limit(request, facts);
                    request.book.add(
                        &holding.symbol,
                        holding.value_usd,
                        normalized.as_ref().map(|fund| fund.published_stock_weight),
                        normalized.is_some(),
                        &mut actual,
                        &mut actual_coverage,
                    );
                    if let Some(mut fund) = normalized {
                        fund.ignored_usd =
                            holding.value_usd * (Decimal::ONE - fund.published_stock_weight);
                        if holding.value_usd != Currency::zero() && fund.ignores_something() {
                            actual_coverage
                                .normalized_funds
                                .entry(holding.symbol.clone())
                                .and_modify(|seen| {
                                    seen.ignored_usd = seen.ignored_usd + fund.ignored_usd
                                })
                                .or_insert(fund);
                        }
                    }
                }
                if actual_coverage.noncompany_usd() > before {
                    unresolved_symbols.insert(holding.symbol.clone());
                }
            }
        }
    }
    let target_equity = total * request.allocation.equity.value();
    if request.target_basis == TargetBasis::ReportedStockMarketValuesV1 {
        add_stock_value_target(
            request
                .target_stock_values
                .as_ref()
                .expect("validated target values"),
            denominator.expect("validated denominator"),
            target_equity,
            &mut target,
            &mut target_coverage,
        )?;
    } else {
        // A stock-only target is normalized by its basis. The explicit limit
        // additionally tolerates its weightless stock rows, and says so.
        let tolerated = (request.target_basis == TargetBasis::PublishedStockOnlyV1)
            .then(|| {
                within_limit(
                    request,
                    request.book.fund_coverage.get(&request.target_fund),
                )
            })
            .flatten();
        request.book.add(
            &request.target_fund,
            target_equity,
            denominator,
            tolerated.is_some(),
            &mut target,
            &mut target_coverage,
        );
        if let Some(fund) = tolerated.filter(|fund| fund.unweighted_stock_rows > 0) {
            target_coverage
                .normalized_funds
                .insert(request.target_fund.clone(), fund);
        }
    }
    let identities: BTreeSet<_> = actual.keys().chain(target.keys()).cloned().collect();
    let companies = identities
        .into_iter()
        .map(|id| {
            let values = row(
                *actual.get(&id).unwrap_or(&Currency::zero()),
                *target.get(&id).unwrap_or(&Currency::zero()),
                total,
            );
            (id, values)
        })
        .collect();
    let complete_stocks =
        actual_coverage.complete_published_stocks() && target_coverage.complete_published_stocks();
    let actual_gap = actual_coverage.noncompany_usd();
    let target_gap = target_coverage.noncompany_usd();
    Ok(Projection {
        schema_version: request.schema_version,
        composition_id: request.composition_id.clone(),
        target_fund: request.target_fund.clone(),
        target_basis: request.target_basis.clone(),
        target_stock_denominator: denominator,
        portfolio_usd: total,
        companies,
        equity: row(equity, target_equity, total),
        bonds: row(bonds, total * request.allocation.bond.value(), total),
        cash: row(cash, total * request.allocation.cash.value(), total),
        unresolved_actual_usd: actual_gap,
        unresolved_target_usd: target_gap,
        unresolved_symbols,
        complete_published_stock_coverage: complete_stocks,
        complete_coverage: complete_stocks
            && actual_gap == Currency::zero()
            && target_gap == Currency::zero()
            && actual_coverage.reported_nonstock_symbols.is_empty()
            && target_coverage.reported_nonstock_symbols.is_empty(),
        actual_coverage,
        target_coverage,
    })
}
