"""Tests for symbol-level buy routing (Moehle Stage 1 + Stage 2).

Verifies that:
1. When a fund has losses, its swap target is used for buys (wash-safe)
2. When no buy_symbols_list is provided, backward compat defaults work
"""

from datetime import date, timedelta
from decimal import Decimal as D

import pytest

from src.planner.config import Config, Equivalents, SymbolMapping, TaxRates
from src.planner.consolidation import YtdTaxPosition
from src.planner.optimizer import OptimizerInputs
from src.planner.optimizer.orchestrator import compute_optimal_actions
from src.planner.types import Cash, Portfolio, TaxLot


# ---------------------------------------------------------------------------
# Helpers (same pattern as test_characterization.py)
# ---------------------------------------------------------------------------

TODAY = date(2026, 4, 4)
TWO_YEARS_AGO = TODAY - timedelta(days=800)
THREE_MONTHS_AGO = TODAY - timedelta(days=90)

TARGET = {
    "US": D("0.60"), "Developed_Intl": D("0.20"),
    "Emerging": D("0.05"), "Bonds": D("0.15"),
}


def _config(**overrides) -> Config:
    defaults = dict(
        allocations={"target": TARGET},
        default_allocation="target",
        eligible_funds=["VTI", "ITOT", "VEA", "IEFA", "VWO", "IEMG", "BND", "BSV"],
        tolerance=D("0.01"),
        expense_ratios={},
        tax_rates=TaxRates(short_term=D("0.32"), long_term=D("0.24")),
        max_data_staleness_days=2,
        wash_sale_window_days=31,
        buy_limit_buffer=D("0.03"),
        commission_per_share=D("0.0035"),
        min_commission=D("0.35"),
        estimated_spread_pct=D("0.0001"),
        min_cash_reserve=D("0"),
        loss_carryforward_st=D("0"),
        loss_carryforward_lt=D("0"),
        future_cash_needs=(),
        expected_cash_inflows=(),
    )
    defaults.update(overrides)
    return Config(**defaults)


def _mapping() -> SymbolMapping:
    return SymbolMapping(
        _mappings={
            "VTI":  {"US": D("1")},
            "ITOT": {"US": D("1")},
            "VEA":  {"Developed_Intl": D("1")},
            "IEFA": {"Developed_Intl": D("1")},
            "VWO":  {"Emerging": D("1")},
            "IEMG": {"Emerging": D("1")},
            "BND":  {"Bonds": D("1")},
            "BSV":  {"Bonds": D("1")},
        },
        _default={"US": D("1")},
        _strict=False,
    )


def _equivalents() -> Equivalents:
    return Equivalents(_pairs={
        "BND": "BSV", "BSV": "BND",
        "VTI": "ITOT", "ITOT": "VTI",
        "VEA": "IEFA", "IEFA": "VEA",
        "VWO": "IEMG", "IEMG": "VWO",
    })


def _lot(symbol, quantity, cost_basis, market_price, open_date=TWO_YEARS_AGO):
    return TaxLot(
        symbol=symbol,
        quantity=D(str(quantity)),
        cost_basis=D(str(cost_basis)),
        open_date=open_date,
        market_price=D(str(market_price)),
        holding_period_date=open_date,
    )


def _portfolio(lots, cash=5000):
    return Portfolio(
        lots=tuple(lots),
        cash=Cash(currency="USD", amount=D(str(cash))),
        realized_trades=(),
        dividends=(),
        export_date=TODAY,
    )


def _zero_ytd():
    return YtdTaxPosition(
        st_gains=D("0"), st_losses=D("0"),
        lt_gains=D("0"), lt_losses=D("0"),
    )


def _run(portfolio, config=None, **kw):
    return compute_optimal_actions(OptimizerInputs(
        portfolio=portfolio,
        mapping=_mapping(),
        equivalents=_equivalents(),
        config=config or _config(),
        target_allocation=TARGET,
        ytd=_zero_ytd(),
        **kw,
    ))


# ---------------------------------------------------------------------------
# Tests
# ---------------------------------------------------------------------------


class TestWashSafeRouting:
    """When BND has losses, buys should route to BSV (swap target)."""

    def test_bond_buy_routes_to_bsv_when_bnd_has_losses(self):
        """BND at a loss -> direction resolver marks BND not-buyable,
        BSV becomes the buy candidate for Bonds."""
        # BND lots at a loss + underweight non-bond classes -> need bond buys
        lots = [
            _lot("VTI", 200, 20000, 180),     # $36,000 US
            _lot("VEA", 100, 4000, 55),        # $5,500 Developed Intl
            _lot("VWO", 30, 1000, 48),         # $1,440 Emerging
            _lot("BND", 100, 10000, 75, open_date=THREE_MONTHS_AGO),  # $7,500 bonds, $2,500 loss
        ]
        # With $10K cash and bonds underweight, solver should buy bonds
        # via BSV (not BND, which has losses)
        portfolio = _portfolio(lots, cash=10000)

        plan = _run(portfolio)

        assert plan.solver_status == "optimal"

        # If there are bond buys, they must go through BSV
        bond_buys = [b for b in plan.buys if b.asset_class == "Bonds"]
        for buy in bond_buys:
            assert buy.symbol == "BSV", (
                f"Expected bond buy via BSV (wash-safe), got {buy.symbol}"
            )


class TestBackwardCompat:
    """Solver works with default buy_symbols_list (no explicit direction)."""

    def test_solver_finds_optimal_without_explicit_directions(self):
        """The orchestrator computes directions internally, so this
        always works. This test just confirms the full pipeline holds."""
        lots = [
            _lot("VTI", 100, 15000, 180),
            _lot("VEA", 100, 5000, 60),
            _lot("VWO", 50, 1200, 50),
            _lot("BND", 60, 4000, 75),
        ]
        portfolio = _portfolio(lots, cash=5000)

        plan = _run(portfolio)

        assert plan.solver_status == "optimal"
        # net_benefit can be slightly negative due to solver rounding
        assert plan.net_benefit >= -5.0


class TestTradePlanShape:
    """Verify TradePlan has expected structure from compute_optimal_actions."""

    def test_plan_has_correct_attributes(self):
        lots = [
            _lot("VTI", 100, 25000, 180, open_date=THREE_MONTHS_AGO),
            _lot("BND", 50, 3500, 75),
            _lot("VEA", 40, 2000, 55),
        ]
        portfolio = _portfolio(lots, cash=2000)
        plan = _run(portfolio)

        assert hasattr(plan, "sells")
        assert hasattr(plan, "buys")
        assert hasattr(plan, "post_trade_allocation")
        assert hasattr(plan, "solver_status")
        assert hasattr(plan, "net_benefit")
        assert hasattr(plan, "total_losses_harvested")
        assert hasattr(plan, "total_gains_realized")
        assert hasattr(plan, "transaction_cost")
        assert hasattr(plan, "cashflow_bond_floor")

        # sells and buys are tuples
        assert isinstance(plan.sells, tuple)
        assert isinstance(plan.buys, tuple)

        # Each sell has the expected fields
        for sell in plan.sells:
            assert hasattr(sell, "symbol")
            assert hasattr(sell, "asset_class")
            assert hasattr(sell, "market_value")
            assert hasattr(sell, "pnl")

        # Each buy has the expected fields
        for buy in plan.buys:
            assert hasattr(buy, "symbol")
            assert hasattr(buy, "asset_class")
            assert hasattr(buy, "dollars")
