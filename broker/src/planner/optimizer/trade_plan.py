"""Immutable trade-plan types for the two-stage optimizer architecture.

Stage 1 (solver) produces a TradePlan; Stage 2 (validator) proves it safe.
Ref: Moehle et al. (2020), "A Disciplined Approach to Portfolio Construction".
"""

from dataclasses import dataclass, field
from decimal import Decimal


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
    # net_benefit: improvement over doing nothing = tax_alpha + CE value of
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


def compute_post_trade_allocation(
    allocation: dict[str, float],
    sells: list[SellAction],
    buys: list[BuyAction],
) -> dict[str, float]:
    """Derive post-trade allocation from current allocation and actions.

    Every sell reduces its class by market_value. Every buy increases
    its class by dollars. Swaps are decomposed into separate sell + buy
    actions upstream, so no special handling is needed here.
    """
    result = dict(allocation)
    for sell in sells:
        for cls, weight in sell.exposure or ((sell.asset_class, Decimal(1)),):
            result[cls] = result.get(cls, 0.0) - sell.market_value * float(weight)
    for buy in buys:
        for cls, weight in buy.exposure or ((buy.asset_class, Decimal(1)),):
            result[cls] = result.get(cls, 0.0) + buy.dollars * float(weight)
    return result
