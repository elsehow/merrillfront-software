"""Tests for transaction cost calculations.

These tests ensure the cost model used by the MIP objective and
the result extractor are identical — a divergence here caused a
bug where reported txn costs were missing buy-side costs.
"""

from decimal import Decimal as D

import pytest

from src.planner.config import Config, TaxRates
from src.planner.optimizer.costs import _buy_cost_rate, _txn_cost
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


class TestBuyCostRate:
    """Unit tests for the shared buy cost rate function."""

    def test_buy_cost_rate_positive(self):
        config = _config()
        rate = _buy_cost_rate(config)
        assert rate > 0

    def test_buy_cost_rate_includes_spread(self):
        config = _config(estimated_spread_pct=D("0.001"))
        rate = _buy_cost_rate(config)
        assert rate >= 0.001

    def test_buy_cost_rate_includes_commission(self):
        config = _config(min_commission=D("1.00"))
        rate_high = _buy_cost_rate(config)
        config_low = _config(min_commission=D("0.01"))
        rate_low = _buy_cost_rate(config_low)
        assert rate_high > rate_low

    def test_buy_cost_rate_deterministic(self):
        config = _config()
        assert _buy_cost_rate(config) == _buy_cost_rate(config)


class TestTxnCost:
    """Unit tests for per-lot transaction cost."""

    def test_minimum_commission_floor(self):
        """Tiny lots still pay min_commission."""
        config = _config(min_commission=D("0.35"))
        cost = _txn_cost(D("0.02"), D("0.0001"), config)
        assert cost >= 0.35

    def test_large_lot_uses_per_share(self):
        """Large lots pay per-share, not min."""
        config = _config(commission_per_share=D("0.0035"), min_commission=D("0.35"))
        cost = _txn_cost(D("100000"), D("1000"), config)
        per_share = 1000 * 0.0035  # $3.50
        assert cost >= per_share  # per-share > min_commission


class TestReportedTxnCostIncludesBuys:
    """Regression test: transaction_cost must include buy-side costs.

    This test would have FAILED before the fix — the old
    _compute_realized_txn_cost only counted sell-side costs,
    missing ~$91 on a $534K buy.
    """

    def test_txn_cost_includes_buy_side(self):
        """When the solver buys, transaction_cost must reflect it."""
        config = _config()
        # Large cash balance forces significant buys
        data = ProblemData.build(
            etf_loss_lots=[],
            stk_loss_lots=[],
            symbol_infos={},
            allocation={"US": D("400000"), "Bonds": D("400000")},
            target_pct={"US": D("0.60"), "Bonds": D("0.40")},
            config=config,
            cash_available=D("200000"),  # lots of excess cash to deploy
            simplification_value=25.0,
            buy_symbols_list=[("Bonds", "Bonds"), ("US", "US")],
            etf_rebal_lots=[],
        )
        result = build_and_solve(data, D("1000000"), D("-25000"), D("0"))

        # The solver should buy with the excess cash
        total_buys = sum(float(v) for v in result.buys.values())

        if total_buys > 0:
            # Transaction cost must include buy-side costs
            expected_buy_cost = _buy_cost_rate(config) * total_buys
            assert float(result.transaction_cost) >= expected_buy_cost * 0.99, (
                f"Transaction cost ${float(result.transaction_cost):.2f} should "
                f"include buy cost ${expected_buy_cost:.2f} on "
                f"${total_buys:,.0f} of buys"
            )
