"""Tests for loss reserve computation."""

from datetime import date
from decimal import Decimal

from src.planner.config import FutureCashNeed
from src.planner.reserve import ReserveEstimate, compute_loss_reserve


def _need(name: str, amount: float) -> FutureCashNeed:
    return FutureCashNeed(name=name, amount=Decimal(str(amount)), target_date=date(2027, 1, 1))


class TestComputeLossReserve:

    def test_zero_cash_needs(self):
        """No future cash needs → zero reserve."""
        result = compute_loss_reserve(
            future_cash_needs=(),
            total_portfolio_value=Decimal("100000"),
            total_cost_basis=Decimal("80000"),
        )
        assert result.suggested_reserve == Decimal("0")
        assert result.total_cash_needs == Decimal("0")
        assert result.total_estimated_gains == Decimal("0")
        assert len(result.events) == 0

    def test_single_cash_need(self):
        """Single cash need → reserve = amount * gain ratio."""
        result = compute_loss_reserve(
            future_cash_needs=(_need("house", 50000),),
            total_portfolio_value=Decimal("200000"),
            total_cost_basis=Decimal("100000"),
        )
        # gain_ratio = (200000-100000)/200000 = 0.50
        # estimated gains = 50000 * 0.50 = 25000
        assert result.portfolio_gain_ratio == Decimal("0.5")
        assert result.total_cash_needs == Decimal("50000")
        assert result.suggested_reserve == Decimal("25000")
        assert len(result.events) == 1
        name, cash, gains = result.events[0]
        assert name == "house"
        assert cash == Decimal("50000")
        assert gains == Decimal("25000")

    def test_multiple_cash_needs(self):
        """Multiple cash needs → reserves sum."""
        needs = (
            _need("house", 50000),
            _need("car", 30000),
        )
        result = compute_loss_reserve(
            future_cash_needs=needs,
            total_portfolio_value=Decimal("200000"),
            total_cost_basis=Decimal("160000"),
        )
        # gain_ratio = (200000-160000)/200000 = 0.20
        # house: 50000 * 0.20 = 10000
        # car: 30000 * 0.20 = 6000
        # total: 16000
        assert result.portfolio_gain_ratio == Decimal("0.20")
        assert result.total_cash_needs == Decimal("80000")
        assert result.suggested_reserve == Decimal("16000")
        assert len(result.events) == 2

    def test_portfolio_with_no_gains(self):
        """Net loss portfolio → gain ratio clamped to 0, zero reserve."""
        result = compute_loss_reserve(
            future_cash_needs=(_need("house", 50000),),
            total_portfolio_value=Decimal("80000"),
            total_cost_basis=Decimal("100000"),
        )
        # gain_ratio = (80000-100000)/80000 = -0.25, clamped to 0
        assert result.portfolio_gain_ratio == Decimal("0")
        assert result.suggested_reserve == Decimal("0")
        assert result.total_estimated_gains == Decimal("0")

    def test_portfolio_value_zero(self):
        """Zero portfolio value → zero reserve, no division error."""
        result = compute_loss_reserve(
            future_cash_needs=(_need("house", 50000),),
            total_portfolio_value=Decimal("0"),
            total_cost_basis=Decimal("0"),
        )
        assert result.suggested_reserve == Decimal("0")
        assert result.portfolio_gain_ratio == Decimal("0")
        assert len(result.events) == 0
