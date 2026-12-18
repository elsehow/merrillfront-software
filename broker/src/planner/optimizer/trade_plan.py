"""Immutable trade-plan types for the two-stage optimizer architecture.

Stage 1 (solver) produces a TradePlan; Stage 2 (validator) proves it safe.
Ref: Moehle et al. (2020), "A Disciplined Approach to Portfolio Construction".
"""

from collections.abc import Mapping
from dataclasses import dataclass, field
from decimal import Decimal

from ..merrillfront_tax import _wire


@dataclass(frozen=True)
class SellAction:
    """A single sell in the trade plan.

    quantity is the shares sold — the whole lot except for fractional
    rebal sells, where market_value/pnl are scaled to the shares sold.
    0.0 means "whole lot" for callers that predate the field.
    """

    symbol: str
    asset_class: str
    market_value: float
    pnl: float
    lot_idx: int
    action: str        # "sell", "swap", "harvest", "rebal_sell", "consolidate"
    quantity: float = 0.0
    exposure: tuple[tuple[str, Decimal], ...] = ()
    lot_id: str | None = None


@dataclass(frozen=True)
class BuyAction:
    """A single buy in the trade plan."""

    symbol: str
    asset_class: str
    dollars: float
    exposure: tuple[tuple[str, Decimal], ...] = ()
    # Populated only by finalize_buy_orders from the executable whole-share order.
    quantity: int | None = None

@dataclass(frozen=True)
class TradePlan:
    """Complete trade plan emitted by the solver, validated before execution.

    All fields are immutable so the validator sees exactly what the solver
    produced — no mutation between stages.
    """

    sells: tuple[SellAction, ...]
    buys: tuple[BuyAction, ...]
    post_trade_allocation: dict[str, float]
    cashflow_bond_floor: float
    # net_benefit: tax_alpha plus position preference and CE value of
    # risk reduced (do-nothing carries the drift penalty at the current
    # deviation). tax_alpha: tax economics only — savings and PV credits
    # minus transaction/basis-reset costs. Both exclude the solver's
    # cash-drag tiebreaker.
    net_benefit: float
    tax_alpha: float
    total_losses_harvested: float
    total_gains_realized: float
    transaction_cost: float
    solver_status: str
    # Bound for the proposed mark-price basket, before integer buy fitting.
    verification: str = ""
    # Total simplification credit the plan collects (count of
    # consolidated symbols × simplification_value_per_symbol, USD).
    # A priced preference, not a market payoff — consumers that report
    # economic value should show it as its own line, never fold it into
    # tax numbers.
    simplification_value: float = 0.0
    # Annualized active risk vs target (sqrt(devᵀΣdev), Σ from the CMA),
    # before and after the plan's trades. The literature's calibration
    # number: Moehle et al. (2021) run 0.2–0.5%; Goldberg-Hand-Cai (2019)
    # report +0.1–0.6% incremental TE from harvesting. None when the
    # config carries no capital market assumptions.
    tracking_error_pre: float | None = None
    tracking_error_post: float | None = None
    source_revision: str = ""
    # Optional provenance when a separate household study was requested.
    household_recommendation_id: str = ""
    tax_scenarios: dict = field(default_factory=dict)
    planning_warnings: tuple[str, ...] = ()
    allocation_anchor: dict[str, float] = field(default_factory=dict)
    allocation_tolerance: dict[str, float] = field(default_factory=dict)
    allocation_before: dict[str, float] = field(default_factory=dict)
    composition_review: dict = field(default_factory=dict)
    verification_context: dict = field(default_factory=dict, repr=False, compare=False)
    verification_receipt: dict = field(default_factory=dict)
    diagnostics: dict | None = None
    # (symbol, first long-term day as ISO text) of stocks whose consolidation
    # is held back until every gain lot earns the long-term rate this tax year.
    deferred_for_lt: tuple[tuple[str, str], ...] = ()
    # The rebalancing rule's own measures of its basket (drift and stock before
    # and after, what the band asked for, what was left out). Empty otherwise.
    rule: dict = field(default_factory=dict)


def deferred_consolidations(plan: TradePlan) -> list[dict]:
    """The held-back consolidations as JSON objects."""
    return [dict(symbol=symbol, long_term_on=long_term_on)
            for symbol, long_term_on in plan.deferred_for_lt]


def _action_mark(action: SellAction | BuyAction, value: float) -> dict:
    return dict(value=value, exposure=dict(action.exposure or ((action.asset_class, 1),)))


def compute_post_trade_allocation(
    allocation: Mapping[str, float | Decimal],
    sells: list[SellAction],
    buys: list[BuyAction],
    *,
    total_value: Decimal | None = None,
    transaction_cost: Decimal = Decimal(0),
) -> dict[str, float]:
    """Mark the proposed allocation and, when supplied with NAV, cash."""
    from .native import invoke

    result = invoke('mark_continuous', _wire(dict(
        opening=dict(allocation),
        sells=[_action_mark(sell, sell.market_value) for sell in sells],
        buys=[_action_mark(buy, buy.dollars) for buy in buys],
        total_value=total_value, transaction_cost=transaction_cost,
    )))
    return {asset_class: float(value) for asset_class, value in result.items()}
