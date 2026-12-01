"""Configuration, refresh and native household comparison payloads.

Top-level configuration, ack responses, and the household comparison
cluster — payloads that don't belong to the portfolio views in
src/planner/views.py.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, TypedDict


@dataclass(frozen=True)
class ConfigPayload:
    """/api/config — allocations, default target, CMA, equity weights.

    last_refresh is currently unread on the frontend (portfolio.last_refresh
    is the consumed mirror) but is kept in the schema to preserve the wire
    format. capital_market_assumptions is shaped {[asset_class]: {mu, sigma},
    correlations: {pair: corr}} but typed loosely here — parseCMA handles
    defaults/fallbacks on the frontend.
    """

    allocations: dict[str, dict[str, float]]
    default_allocation: str
    last_refresh: str | None
    capital_market_assumptions: dict[str, Any]
    equity_weights: dict[str, float]
    brackets_year: int | None
    """Statutory year of the bracket tables in use (merrillfront data/tax)."""


@dataclass(frozen=True)
class RefreshPricesAck:
    """/api/refresh-prices — minimal POST acknowledgement."""

    ok: bool


class HouseholdGoalDelta(TypedDict):
    id: str
    priority: int
    delta: float
    ci95: float
    delta_jnd: float
    jnd: float
    material: bool
    real: bool
    consequence: str


class HouseholdGoalComparison(TypedDict):
    provenance: dict[str, Any]
    n_common_seeds: int
    verdict: dict[str, Any]
    decision: dict[str, Any]
    goals: list[HouseholdGoalDelta]
    price: dict[str, Any]


class CompanyExposureChange(TypedDict):
    id: str
    name: str
    before_usd: float
    after_usd: float


class TradeExposureComparison(TypedDict):
    changes: list[CompanyExposureChange]
    equity_before_usd: float
    equity_after_usd: float
    unresolved_before_usd: float
    unresolved_after_usd: float
    fees_usd: float
    positions_before: int
    positions_after: int


class HouseholdTradeExposures(TypedDict):
    schema_version: int
    candidates: dict[str, TradeExposureComparison]
    assumed_equity_usd: float
    warnings: list[str]


class SecurityRiskReceipt(TypedDict):
    sha256: str
    measured_direct_fraction: float
    prior_symbols: list[str]
    calibrated_on: str
    residual_scale: float


class HouseholdTaxCosts(TypedDict):
    us_incremental_tax_usd: float
    ca: dict[str, dict[str, float]]


class CashCompensation(TypedDict):
    status: str
    value_usd: float | None
    lower_usd: float
    upper_usd: float
    reason: str


class SearchProposal(TypedDict):
    id: str
    turnover_usd: float
    fees_usd: float
    losses_harvested_usd: float


class ExcludedProposal(TypedDict):
    id: str
    reason: str


class ProposalReceipt(TypedDict):
    candidates: list[SearchProposal]
    excluded: list[ExcludedProposal]
    reference_kind: str
    configured_cash_minimum_usd: float


class ResourceComparison(TypedDict):
    delta_ce_usd: float
    interval_low_usd: float
    interval_high_usd: float
    guardrails_passed: bool
    supported_improvement: bool


class HouseholdSearch(TypedDict):
    objective: str
    explanation: str
    resource_comparisons: dict[str, ResourceComparison]
    recommended_id: str
    provisional_id: str | None
    status: str
    selection_eligible: bool
    blockers: list[str]
    proposals: ProposalReceipt
    cash_values: dict[str, CashCompensation]
    search_scope: str


class HouseholdComparisonResponse(TypedDict):
    engine: str
    paths: int
    as_of: str
    policy: str
    params: dict[str, Any]
    candidates: list[dict[str, Any]]
    comparisons: dict[str, HouseholdGoalComparison]
    limitations: list[str]
    receipt: dict[str, Any]
    exposures: HouseholdTradeExposures
    security_risk: SecurityRiskReceipt
    tax_costs: HouseholdTaxCosts
    search: HouseholdSearch
    recommendation: dict[str, Any]
    broker_review: dict[str, Any]
    review: dict[str, Any]
