"""Exercise the order adapter with fractional quantities and warning metadata."""
from dataclasses import dataclass
from datetime import date
from decimal import Decimal

from src.planner.config import Equivalents
from src.planner.optimizer.trade_plan import BuyAction, SellAction, TradePlan
from src.planner.orders import _aggregate_sells_from_plan


@dataclass
class _StubLot:
    symbol: str
    quantity: Decimal
    open_date: date | None = None


@dataclass
class _StubPortfolio:
    lots: list


def _make_plan(sells: list[SellAction], buys: list[BuyAction] | None = None) -> TradePlan:
    return TradePlan(
        sells=tuple(sells),
        buys=tuple(buys or ()),
        post_trade_allocation={},
        cashflow_bond_floor=0.0,
        net_benefit=0.0,
        tax_alpha=0.0,
        total_losses_harvested=0.0,
        total_gains_realized=0.0,
        transaction_cost=0.0,
        solver_status="optimal",
    )


def test_sale_summary_uses_quantities_and_preserves_warning_order():
    portfolio = _StubPortfolio([_StubLot("Z", Decimal(".1"), date(2030, 4, 1)),
                                _StubLot("A", Decimal(1)), _StubLot("Z", Decimal(".2"))])
    plan = _make_plan([SellAction("Z", "US", 10., -4., 0, "sell", .1),
                       SellAction("A", "US", 25., 2., 1, "consolidate", .5),
                       SellAction("Z", "US", 20., 1., 2, "sell")],
                      [BuyAction("B", "US", 20.)])
    rows = _aggregate_sells_from_plan(plan, portfolio, Equivalents({"Z": "B"}), date(2030, 5, 1))
    assert list(rows) == ["Z", "A"]
    assert rows["Z"] == (.3, 30., -3., True, ("ibkr_equivalent_swap", "recent_lot_30d"))
    assert rows["A"] == (.5, 25., 2., False, ())
