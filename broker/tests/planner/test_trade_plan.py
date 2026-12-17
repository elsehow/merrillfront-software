"""Tests for TradePlan types and compute_post_trade_allocation."""

from dataclasses import replace
from decimal import Decimal

import pytest

from src.planner.optimizer.trade_plan import (
    BuyAction,
    SellAction,
    TradePlan,
    compute_post_trade_allocation,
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


ALLOC = {"us_equity": 5000.0, "intl_equity": 3000.0, "bonds": 2000.0}


# ---------------------------------------------------------------------------
# Tests
# ---------------------------------------------------------------------------


class TestComputePostTradeAllocation:
    def test_sells_reduce_allocation(self):
        sells = [_sell(asset_class="us_equity", market_value=800.0)]
        result = compute_post_trade_allocation(ALLOC, sells, [])
        assert result["us_equity"] == pytest.approx(5000.0 - 800.0)
        assert result["intl_equity"] == pytest.approx(3000.0)
        assert result["bonds"] == pytest.approx(2000.0)

    def test_buys_increase_allocation(self):
        buys = [_buy(asset_class="bonds", dollars=500.0)]
        result = compute_post_trade_allocation(ALLOC, [], buys)
        assert result["bonds"] == pytest.approx(2000.0 + 500.0)
        assert result["us_equity"] == pytest.approx(5000.0)

    def test_combined(self):
        """Sell reduces one class, buy increases another."""
        sells = [
            _sell(asset_class="us_equity", market_value=600.0, action="harvest", lot_idx=0),
            _sell(asset_class="intl_equity", market_value=400.0, action="rebal_sell", lot_idx=1),
        ]
        buys = [
            _buy(asset_class="us_equity", dollars=600.0),  # harvest rebuy
            _buy(asset_class="bonds", dollars=300.0),
        ]
        result = compute_post_trade_allocation(ALLOC, sells, buys)
        assert result["us_equity"] == pytest.approx(5000.0 - 600.0 + 600.0)  # sell + rebuy = neutral
        assert result["intl_equity"] == pytest.approx(3000.0 - 400.0)
        assert result["bonds"] == pytest.approx(2000.0 + 300.0)

    def test_does_not_mutate_input(self):
        alloc = {"us_equity": 5000.0}
        compute_post_trade_allocation(alloc, [_sell(market_value=100.0)], [])
        assert alloc["us_equity"] == 5000.0

    def test_weighted_allocation_and_cash_at_marks(self):
        buy = replace(_buy(dollars=100.), exposure=(
            ("us_equity", Decimal(".8")), ("bonds", Decimal(".2")),
        ))
        result = compute_post_trade_allocation(
            {"us_equity": Decimal("500.15"), "bonds": Decimal("200.35")},
            [_sell(market_value=50.)], [buy],
            total_value=Decimal("950.50"), transaction_cost=Decimal(".37"),
        )
        assert result == {"us_equity": 530.15, "bonds": 220.35, "Cash": 199.63}


class TestTradePlanConstruction:
    def test_trade_plan_construction(self):
        sell = _sell()
        buy = _buy()
        plan = TradePlan(
            sells=(sell,),
            buys=(buy,),
            post_trade_allocation={"us_equity": 5000.0},
            cashflow_bond_floor=1000.0,
            net_benefit=200.0,
            tax_alpha=0.0,
            total_losses_harvested=100.0,
            total_gains_realized=50.0,
            transaction_cost=10.0,
            solver_status="optimal",
        )
        assert plan.sells == (sell,)
        assert plan.buys == (buy,)
        assert plan.solver_status == "optimal"

    def test_trade_plan_is_frozen(self):
        plan = TradePlan(
            sells=(), buys=(),
            post_trade_allocation={},
            cashflow_bond_floor=0.0, net_benefit=0.0, tax_alpha=0.0,
            total_losses_harvested=0.0, total_gains_realized=0.0,
            transaction_cost=0.0, solver_status="optimal",
        )
        with pytest.raises(AttributeError):
            plan.net_benefit = 999.0  # type: ignore[misc]
