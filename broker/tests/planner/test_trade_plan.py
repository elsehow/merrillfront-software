"""Tests for TradePlan types."""

import pytest

from src.planner.optimizer.trade_plan import (
    BuyAction,
    SellAction,
    TradePlan,
)


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------


def _sell(
    symbol: str = "SPY",
    asset_class: str = "us_equity",
    market_value: float = 1000.0,
    pnl: float = -100.0,
    lot_idx: int = 0,
    action: str = "harvest",
) -> SellAction:
    return SellAction(
        symbol=symbol,
        asset_class=asset_class,
        market_value=market_value,
        pnl=pnl,
        lot_idx=lot_idx,
        action=action,
    )


def _buy(
    symbol: str = "VTI",
    asset_class: str = "us_equity",
    dollars: float = 1000.0,
) -> BuyAction:
    return BuyAction(symbol=symbol, asset_class=asset_class, dollars=dollars)


# ---------------------------------------------------------------------------
# Tests
# ---------------------------------------------------------------------------


class TestTradePlanConstruction:
    def test_trade_plan_construction(self):
        sell = _sell()
        buy = _buy()
        plan = TradePlan(
            sells=(sell,),
            buys=(buy,),
            post_trade_allocation={"us_equity": 5000.0},
            cashflow_bond_floor=1000.0,
            total_losses_harvested=100.0,
            total_gains_realized=50.0,
            transaction_cost=10.0,
            solver_status="rule",
        )
        assert plan.sells == (sell,)
        assert plan.buys == (buy,)
        assert plan.solver_status == "rule"

    def test_trade_plan_is_frozen(self):
        plan = TradePlan(
            sells=(), buys=(),
            post_trade_allocation={},
            cashflow_bond_floor=0.0,
            total_losses_harvested=0.0, total_gains_realized=0.0,
            transaction_cost=0.0, solver_status="rule",
        )
        with pytest.raises(AttributeError):
            plan.transaction_cost = 999.0  # type: ignore[misc]
