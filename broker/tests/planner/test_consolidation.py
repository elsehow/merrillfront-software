"""Tests for YTD tax position computation."""

from datetime import date, timedelta
from decimal import Decimal

from src.planner.consolidation import (
    YtdTaxPosition,
    compute_ytd_tax_position,
)
from src.planner.types import RealizedTrade


class TestComputeYtdTaxPosition:
    """Tests for compute_ytd_tax_position."""

    def test_empty_trades(self):
        """No trades produces all-zero position."""
        pos = compute_ytd_tax_position(())
        assert pos.st_gains == Decimal(0)
        assert pos.st_losses == Decimal(0)
        assert pos.lt_gains == Decimal(0)
        assert pos.lt_losses == Decimal(0)
        assert pos.net_st == Decimal(0)
        assert pos.net_lt == Decimal(0)
        assert pos.net_total == Decimal(0)

    def test_mixed_st_lt_gains_losses(self):
        """Mix of ST/LT gains and losses are bucketed correctly."""
        today = date.today()
        trades = (
            # Short-term gain (held 100 days, +$200)
            RealizedTrade(
                symbol="A",
                trade_date=today,
                quantity=Decimal("10"),
                realized_pnl=Decimal("200"),
                cost_basis=Decimal("0"),
                open_date=today - timedelta(days=100),
            ),
            # Short-term loss (held 50 days, -$150)
            RealizedTrade(
                symbol="B",
                trade_date=today,
                quantity=Decimal("5"),
                realized_pnl=Decimal("-150"),
                cost_basis=Decimal("0"),
                open_date=today - timedelta(days=50),
            ),
            # Long-term gain (held 400 days, +$500)
            RealizedTrade(
                symbol="C",
                trade_date=today,
                quantity=Decimal("20"),
                realized_pnl=Decimal("500"),
                cost_basis=Decimal("0"),
                open_date=today - timedelta(days=400),
            ),
            # Long-term loss (held 700 days, -$300)
            RealizedTrade(
                symbol="D",
                trade_date=today,
                quantity=Decimal("8"),
                realized_pnl=Decimal("-300"),
                cost_basis=Decimal("0"),
                open_date=today - timedelta(days=700),
            ),
        )

        pos = compute_ytd_tax_position(trades)
        assert pos.st_gains == Decimal("200")
        assert pos.st_losses == Decimal("-150")
        assert pos.lt_gains == Decimal("500")
        assert pos.lt_losses == Decimal("-300")
        assert pos.net_st == Decimal("50")
        assert pos.net_lt == Decimal("200")
        assert pos.net_total == Decimal("250")
