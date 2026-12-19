"""Tests for core domain types."""

from datetime import date, timedelta
from decimal import Decimal

import pytest

from src.planner.types import Cash, Portfolio, RealizedTrade, TaxLot, Trade


class TestTaxLot:
    """Tests for TaxLot dataclass."""

    def test_market_value(self):
        """market_value = quantity * market_price."""
        lot = TaxLot(
            symbol="VTI",
            quantity=Decimal("10"),
            cost_basis=Decimal("1000"),
            open_date=date(2024, 1, 1),
            market_price=Decimal("150"),
            holding_period_date=date(2024, 1, 1),
        )
        assert lot.market_value == Decimal("1500")

    def test_unrealized_pnl_gain(self):
        """unrealized_pnl = market_value - cost_basis (gain case)."""
        lot = TaxLot(
            symbol="VTI",
            quantity=Decimal("10"),
            cost_basis=Decimal("1000"),
            open_date=date(2024, 1, 1),
            market_price=Decimal("150"),
            holding_period_date=date(2024, 1, 1),
        )
        # market_value = 1500, cost_basis = 1000, pnl = 500
        assert lot.unrealized_pnl == Decimal("500")

    def test_unrealized_pnl_loss(self):
        """unrealized_pnl = market_value - cost_basis (loss case)."""
        lot = TaxLot(
            symbol="VTI",
            quantity=Decimal("10"),
            cost_basis=Decimal("2000"),
            open_date=date(2024, 1, 1),
            market_price=Decimal("150"),
            holding_period_date=date(2024, 1, 1),
        )
        # market_value = 1500, cost_basis = 2000, pnl = -500
        assert lot.unrealized_pnl == Decimal("-500")


class TestCash:
    """Tests for Cash dataclass."""

    def test_cash_with_usd_currency(self):
        """Cash can be created with USD currency."""
        cash = Cash(currency="USD", amount=Decimal("10000"))
        assert cash.currency == "USD"
        assert cash.amount == Decimal("10000")


class TestTrade:
    """Tests for Trade dataclass."""

    def test_trade_buy_action(self):
        """Trade with BUY action."""
        trade = Trade(symbol="VTI", quantity=Decimal("10"), action="BUY")
        assert trade.symbol == "VTI"
        assert trade.quantity == Decimal("10")
        assert trade.action == "BUY"

    def test_trade_sell_action(self):
        """Trade with SELL action."""
        trade = Trade(symbol="VTI", quantity=Decimal("5"), action="SELL")
        assert trade.action == "SELL"

    def test_trade_default_order_type_is_mkt(self):
        """Trade defaults to MKT order_type."""
        trade = Trade(symbol="VTI", quantity=Decimal("10"), action="BUY")
        assert trade.order_type == "MKT"

    def test_trade_limit_order_with_price(self):
        """Trade can be created with LMT order type and limit price."""
        trade = Trade(
            symbol="VTI",
            quantity=Decimal("10"),
            action="BUY",
            order_type="LMT",
            limit_price=Decimal("344.15"),
        )
        assert trade.order_type == "LMT"
        assert trade.limit_price == Decimal("344.15")

    def test_trade_default_limit_price_is_none(self):
        """Trade defaults to None limit_price."""
        trade = Trade(symbol="VTI", quantity=Decimal("10"), action="SELL")
        assert trade.limit_price is None


class TestRealizedTrade:
    """Tests for RealizedTrade dataclass."""

    def test_realized_trade_with_pnl(self):
        """RealizedTrade stores realized_pnl and open_date."""
        realized = RealizedTrade(
            symbol="VTI",
            trade_date=date(2024, 6, 15),
            quantity=Decimal("5"),
            realized_pnl=Decimal("250.50"),
            cost_basis=Decimal("1000"),
            open_date=date(2023, 1, 10),
        )
        assert realized.symbol == "VTI"
        assert realized.trade_date == date(2024, 6, 15)
        assert realized.quantity == Decimal("5")
        assert realized.realized_pnl == Decimal("250.50")
        assert realized.open_date == date(2023, 1, 10)


class TestPortfolio:
    """Tests for Portfolio dataclass."""

    def test_total_value_is_lots_plus_cash(self):
        """total_value = sum of lot market values + cash amount."""
        lot1 = TaxLot(
            symbol="VTI",
            quantity=Decimal("10"),
            cost_basis=Decimal("1000"),
            open_date=date(2024, 1, 1),
            market_price=Decimal("150"),
            holding_period_date=date(2024, 1, 1),
        )
        lot2 = TaxLot(
            symbol="VXUS",
            quantity=Decimal("20"),
            cost_basis=Decimal("2000"),
            open_date=date(2024, 2, 1),
            market_price=Decimal("60"),
            holding_period_date=date(2024, 2, 1),
        )
        cash = Cash(currency="USD", amount=Decimal("5000"))
        portfolio = Portfolio(
            lots=(lot1, lot2),
            cash=cash,
            realized_trades=(),
            dividends=(),
            export_date=date(2024, 6, 1),
        )
        # lot1 = 10 * 150 = 1500
        # lot2 = 20 * 60 = 1200
        # cash = 5000
        # total = 7700
        assert portfolio.total_value == Decimal("7700")


@pytest.mark.parametrize('balances,expected', [
    ((), '2200'),
    ((('USD', Decimal(2000)), ('CAD', Decimal(300))), '2000'),
    ((('CAD', Decimal(3300)),), '0'),
])
def test_usd_custody_is_distinct_from_total_cash_valuation(balances, expected):
    cash = Cash('USD', Decimal(2200), balances=balances)
    assert cash.usd_balance == Decimal(expected)
    assert cash.amount == Decimal(2200)
    portfolio = Portfolio((), cash, (), (), None)
    assert portfolio.total_value == Decimal(2200)
