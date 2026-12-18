//! Bounded, invented-only marked-balance exercise. NOT a lot/tax optimizer.
//!
//! Exhaustively searches one equal-dollar equity reallocation on a declared
//! grid. No orders, prices, broker/account routes, cost bases, forecasts, or
//! covariance. The uncalibrated objective is squared company drift weight.
//! Realistic taxes/costs are unsupported, not silently estimated as zero.
use crate::asset_location::AllocationWeight;
use crate::composition::{
    CompositionError, MarkedHolding, Projection, ProjectionRequest, TargetBasis, project,
};
use domain::AssetClass;
use domain::currency::{Currency, USD};
use domain::symbol::Symbol;
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PaperPolicy {
    pub candidate_symbols: BTreeSet<Symbol>,
    pub step_usd: Currency<USD>,
    pub max_transfer_usd: Currency<USD>,
    /// Sell-side dollars / portfolio dollars. Buy-side doubles gross turnover.
    pub max_one_way_turnover: AllocationWeight,
    pub min_squared_drift_improvement: Decimal,
    pub evaluation_limit: u32,
    /// Explicit invented-scenario assumption, never inferred from missing lots.
    pub invented_zero_tax_zero_costs: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PaperRequest {
    pub(crate) schema_version: u32,
    pub projection: ProjectionRequest,
    pub policy: PaperPolicy,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PaperStatus {
    Blocked,
    NoChange,
    Proposed,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PaperTransfer {
    pub from_symbol: Symbol,
    pub to_symbol: Symbol,
    pub value_usd: Currency<USD>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PaperResult {
    pub(crate) schema_version: u32,
    pub status: PaperStatus,
    pub reasons: Vec<String>,
    pub(crate) model: String,
    pub recommendation_eligible: bool,
    pub before: Projection,
    pub after: Option<Projection>,
    pub after_holdings: Option<Vec<MarkedHolding>>,
    pub transfer: Option<PaperTransfer>,
    pub objective_before: Decimal,
    pub objective_after: Option<Decimal>,
    pub candidates_evaluated: u32,
}

fn objective(projection: &Projection) -> Decimal {
    projection
        .companies
        .values()
        .filter_map(|c| c.drift_weight)
        .map(|w| w * w)
        .sum()
}

fn eligible(request: &ProjectionRequest, symbol: &Symbol) -> bool {
    let book = &request.book;
    if book.estimated_identity_symbols.contains(symbol) {
        return false;
    }
    if book.direct.contains_key(symbol) {
        return true;
    }
    book.fund_coverage.get(symbol).is_some_and(|f| {
        f.unweighted_equity_rows == 0
            && f.reported_categories.values().all(|c| c.rows == 0)
            && f.published_equity_weight.value() == Decimal::ONE
            && book.funds[symbol]
                .values()
                .map(|w| w.value())
                .sum::<Decimal>()
                == Decimal::ONE
    })
}

pub fn search(request: &PaperRequest) -> Result<PaperResult, CompositionError> {
    let before = project(&request.projection)?;
    let base = objective(&before);
    let mut result = PaperResult {
        schema_version: 1,
        status: PaperStatus::Blocked,
        reasons: vec![],
        model: "invented_marked_equity_grid_zero_friction_v1".into(),
        recommendation_eligible: false,
        before,
        after: None,
        after_holdings: None,
        transfer: None,
        objective_before: base,
        objective_after: None,
        candidates_evaluated: 0,
    };
    let r = &request.projection;
    let policy = &request.policy;
    if request.schema_version != 1
        || r.schema_version != 2
        || r.target_basis != TargetBasis::PublishedStockOnlyV1
    {
        result
            .reasons
            .push("Requires schema 2 projection and explicit stock-only target policy".into());
    }
    if !policy.invented_zero_tax_zero_costs {
        result.reasons.push("Taxes, lots, account constraints and costs are unsupported; this exercise requires explicit invented zero-friction assumptions".into());
    }
    if !result.before.complete_coverage {
        result
            .reasons
            .push("Incomplete/full-fund or estimated exposure coverage; measurement only".into());
    }
    if policy.step_usd <= Currency::zero()
        || policy.max_transfer_usd < Currency::zero()
        || policy.min_squared_drift_improvement < Decimal::ZERO
        || policy.min_squared_drift_improvement > Decimal::from(2)
        || policy.evaluation_limit == 0
        || policy.evaluation_limit > 10_000
        || policy.candidate_symbols.len() > 128
    {
        result
            .reasons
            .push("Invalid or unbounded paper search policy".into());
    }
    let mut classes = BTreeMap::new();
    let mut sellers = BTreeMap::new();
    for h in &r.holdings {
        if classes
            .insert(h.symbol.clone(), h.asset_class)
            .is_some_and(|c| c != h.asset_class)
        {
            result
                .reasons
                .push("One symbol has conflicting instrument classifications".into());
        }
        if matches!(h.asset_class, AssetClass::Equity | AssetClass::Reit) {
            let amount = sellers.entry(h.symbol.clone()).or_insert(Currency::zero());
            *amount = *amount + h.value_usd;
        }
    }
    for symbol in &policy.candidate_symbols {
        if !eligible(r, symbol)
            || classes
                .get(symbol)
                .is_some_and(|c| !matches!(c, AssetClass::Equity | AssetClass::Reit))
        {
            result.reasons.push(format!(
                "Unsupported candidate equity symbol: {}",
                symbol.as_str()
            ));
        }
    }
    if !result.reasons.is_empty() {
        return Ok(result);
    }
    let limit = policy
        .max_transfer_usd
        .min(result.before.portfolio_usd * policy.max_one_way_turnover.value());
    let steps = limit
        .amount()
        .checked_div(policy.step_usd.amount())
        .and_then(|n| n.floor().to_u32());
    let Some(steps) = steps.filter(|n| *n <= 1000) else {
        result
            .reasons
            .push("Paper grid exceeds 1000 transfer steps".into());
        return Ok(result);
    };
    let upper_bound =
        u64::from(steps) * sellers.len() as u64 * policy.candidate_symbols.len() as u64;
    let fund_size = |symbol: &Symbol| {
        r.book
            .funds
            .get(symbol)
            .map_or(0, |weights| weights.len() as u64)
    };
    // Projection expands each marked equity balance independently. Counting
    // only the book misses repeated balances in a large fund across accounts.
    // Include the target and the largest possible additional buy-side expansion
    // even if that conservatively counts a held buy symbol twice.
    let held_constituents = r
        .holdings
        .iter()
        .filter(|h| matches!(h.asset_class, AssetClass::Equity | AssetClass::Reit))
        .map(|h| fund_size(&h.symbol))
        .sum::<u64>();
    let buy_constituents = policy
        .candidate_symbols
        .iter()
        .map(fund_size)
        .max()
        .unwrap_or(0);
    let work_per_candidate = r.holdings.len() as u64
        + 1 // A new buy symbol can add a marked holding.
        + r.book.funds.values().map(|f| f.len() as u64).sum::<u64>()
        + r.book.direct.len() as u64
        + held_constituents
        + fund_size(&r.target_fund)
        + buy_constituents;
    if upper_bound.saturating_mul(work_per_candidate) > 2_000_000 {
        result.reasons.push(
            "Paper grid exceeds bounded projection-work budget; narrow the universe or grid".into(),
        );
        return Ok(result);
    }
    if upper_bound > u64::from(policy.evaluation_limit) {
        result.reasons.push("Paper grid exceeds evaluation limit; narrow it explicitly rather than silently truncate".into());
        return Ok(result);
    }
    result.status = PaperStatus::NoChange;
    let mut best = base;
    for (from, available) in sellers {
        for to in &policy.candidate_symbols {
            if &from == to {
                continue;
            }
            for step in 1..=steps {
                let dollars = policy.step_usd * Decimal::from(step);
                if dollars > available {
                    break;
                }
                let mut candidate = r.clone();
                let mut remaining = dollars;
                for h in &mut candidate.holdings {
                    if h.symbol == from
                        && matches!(h.asset_class, AssetClass::Equity | AssetClass::Reit)
                    {
                        let take = remaining.min(h.value_usd);
                        h.value_usd = h.value_usd - take;
                        remaining = remaining - take;
                    }
                }
                if let Some(h) = candidate.holdings.iter_mut().find(|h| &h.symbol == to) {
                    h.value_usd = h.value_usd + dollars;
                } else {
                    candidate.holdings.push(MarkedHolding {
                        symbol: to.clone(),
                        asset_class: AssetClass::Equity,
                        value_usd: dollars,
                    });
                }
                let after = project(&candidate)?;
                result.candidates_evaluated += 1;
                if !after.complete_coverage
                    || after.portfolio_usd != result.before.portfolio_usd
                    || after.equity.actual_usd != result.before.equity.actual_usd
                    || after.bonds.actual_usd != result.before.bonds.actual_usd
                    || after.cash.actual_usd != result.before.cash.actual_usd
                {
                    return Err(CompositionError(
                        "Paper reallocation failed projection/conservation gates".into(),
                    ));
                }
                let score = objective(&after);
                // Deterministic ties retain the first lexicographic pair/step.
                if score < best {
                    best = score;
                    result.after = Some(after);
                    result.after_holdings = Some(candidate.holdings);
                    result.transfer = Some(PaperTransfer {
                        from_symbol: from.clone(),
                        to_symbol: to.clone(),
                        value_usd: dollars,
                    });
                }
            }
        }
    }
    if base - best > policy.min_squared_drift_improvement {
        result.status = PaperStatus::Proposed;
        result.objective_after = Some(best);
        result.reasons.push("Best single-pair grid reallocation; invented zero taxes/costs, not global or tax-aware optimization".into());
    } else {
        result.after = None;
        result.after_holdings = None;
        result.transfer = None;
        result.objective_after = Some(base);
        result.reasons.push(
            "No permissible grid reallocation exceeds the declared improvement threshold".into(),
        );
    }
    Ok(result)
}
