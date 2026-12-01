"""Test: optimizer should not harvest lots where txn cost exceeds benefit.

An invented fractional lot has a loss smaller than the minimum commission.
The optimizer should skip it even when another lot is worth harvesting.
"""

from decimal import Decimal as D

import pytest

from src.planner.config import Config, TaxRates
from src.planner.optimizer import OptLot, ProblemData, build_and_solve, filter_rebal_lots


def _config(**overrides) -> Config:
    defaults = dict(
        allocations={"target": {"US": D("0.60"), "Bonds": D("0.40")}},
        default_allocation="target",
        eligible_funds=["VTI", "BND"],
        tolerance=D("0.01"), expense_ratios={},
        tax_rates=TaxRates(short_term=D("0.32"), long_term=D("0.24")),
        max_data_staleness_days=2, wash_sale_window_days=31,
        buy_limit_buffer=D("0.03"), commission_per_share=D("0.0035"),
        min_commission=D("0.35"), estimated_spread_pct=D("0.0001"),
        min_cash_reserve=D("0"), loss_carryforward_st=D("0"),
        loss_carryforward_lt=D("0"),
        future_cash_needs=(), expected_cash_inflows=(),
    )
    defaults.update(overrides)
    return Config(**defaults)


def _lot(symbol, mv, pnl, asset_class, idx=0, quantity=100, **kw):
    return OptLot(
        idx=idx, symbol=symbol, quantity=D(str(quantity)),
        market_value=D(str(mv)), pnl=D(str(pnl)),
        is_long_term=kw.get("is_long_term", False),
        asset_class=asset_class, is_etf=kw.get("is_etf", False),
        swap_target=kw.get("swap_target"),
        wash_restricted=False,
    )


class TestTinyLotNotHarvested:
    """The optimizer should not harvest lots where cost exceeds benefit."""

    def test_dust_lot_not_harvested(self):
        """Invented two-millishare lot: $7 price, $10 basis per share."""
        dust = _lot("DUST", 0.014, -0.006, "US", idx=0, quantity=0.002)
        # Add a normal lot so the solver has something to do
        normal = _lot("AAPL", 10000, -500, "US", idx=1, quantity=10,
                       swap_target="ITOT", is_etf=True)

        config = _config()
        alloc = {"US": D("500000"), "Bonds": D("500000")}
        target = {"US": D("0.60"), "Bonds": D("0.40")}

        data = ProblemData.build(
            etf_loss_lots=[normal],
            stk_loss_lots=[dust],
            symbol_infos={},
            allocation=alloc,
            target_pct=target,
            config=config,
            cash_available=D("5000"),
            simplification_value=25.0,
            buy_symbols_list=[(c, c) for c in sorted(target)],
            etf_rebal_lots=[],
        )
        result = build_and_solve(data, D("1000000"), D("-25000"), D("0"))

        # The dust lot should NOT appear in stock harvests
        harvested_idxs = {a.lot_idx for a in result.stock_harvests}
        assert 0 not in harvested_idxs, (
            f"Invented dust lot (DUST, loss=$0.006) was harvested — "
            f"txn cost (${0.35}) exceeds benefit"
        )

    def test_worthwhile_lot_still_harvested(self):
        """A lot with meaningful loss SHOULD still be harvested."""
        good_lot = _lot("AAPL", 10000, -500, "US", idx=0, quantity=10,
                         swap_target="ITOT", is_etf=True)

        config = _config()
        alloc = {"US": D("500000"), "Bonds": D("500000")}
        target = {"US": D("0.60"), "Bonds": D("0.40")}

        data = ProblemData.build(
            etf_loss_lots=[good_lot],
            stk_loss_lots=[],
            symbol_infos={},
            allocation=alloc,
            target_pct=target,
            config=config,
            cash_available=D("5000"),
            simplification_value=25.0,
            buy_symbols_list=[(c, c) for c in sorted(target)],
            etf_rebal_lots=[],
        )
        result = build_and_solve(data, D("1000000"), D("-25000"), D("0"))

        assert len(result.etf_sells) > 0, "Lot with $500 loss should be harvested"
