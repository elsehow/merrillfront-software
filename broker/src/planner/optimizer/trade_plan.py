"""Immutable trade-plan types: the rebalancing rule's basket and its review state."""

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
    """Complete trade plan emitted by the rebalancing rule, reviewed before execution.

    All fields are immutable so each review sees exactly what the rule
    produced — no mutation between stages.
    """

    sells: tuple[SellAction, ...]
    buys: tuple[BuyAction, ...]
    post_trade_allocation: dict[str, float]
    cashflow_bond_floor: float
    total_losses_harvested: float
    total_gains_realized: float
    transaction_cost: float
    solver_status: str
    source_revision: str = ""
    tax_scenarios: dict = field(default_factory=dict)
    planning_warnings: tuple[str, ...] = ()
    allocation_anchor: dict[str, float] = field(default_factory=dict)
    allocation_tolerance: dict[str, float] = field(default_factory=dict)
    composition_review: dict = field(default_factory=dict)
    verification_context: dict = field(default_factory=dict, repr=False, compare=False)
    verification_receipt: dict = field(default_factory=dict)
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
