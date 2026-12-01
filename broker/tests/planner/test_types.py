"""Tests for core domain types."""

from datetime import date, timedelta
from decimal import Decimal

import pytest

from src.planner.types import (
    Cash, Portfolio, RealizedTrade, TaxLot, Trade, is_long_term_holding,
    long_term_anniversary,
)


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

    def _lot(self, acquired: date) -> TaxLot:
        return TaxLot(
            symbol="VTI",
            quantity=Decimal("10"),
            cost_basis=Decimal("1000"),
            open_date=acquired,
            market_price=Decimal("150"),
            holding_period_date=acquired,
        )

    def test_is_long_term_the_day_after_the_anniversary(self):
        """IRC §1222 'more than one year', counted on the calendar (Pub. 550:
        bought Feb 5, sold Feb 5 next year is short-term; Feb 6 is long)."""
        lot = self._lot(date(2025, 2, 5))
        assert lot.is_long_term(date(2026, 2, 5)) is False
        assert lot.is_long_term(date(2026, 2, 6)) is True

    def test_leap_day_in_the_holding_period_does_not_shorten_it(self):
        """Bought 2024-02-28, sold 2025-02-28: 366 days but still exactly
        one year — short-term. `> 365 days` called this long-term."""
        lot = self._lot(date(2024, 2, 28))
        assert (date(2025, 2, 28) - date(2024, 2, 28)).days == 366
        assert lot.is_long_term(date(2025, 2, 28)) is False
        assert lot.is_long_term(date(2025, 3, 1)) is True

    def test_leap_day_acquisition_rolls_to_feb_28(self):
        lot = self._lot(date(2024, 2, 29))
        assert lot.is_long_term(date(2025, 2, 28)) is False
        assert lot.is_long_term(date(2025, 3, 1)) is True

    def test_matches_merrillfront_classify_holding_period(self):
        """Same rule as merrillfront crates/tax/src/us/cap_gains.rs: the
        anniversary is the last short-term day, Feb-29 → Feb-28."""
        assert long_term_anniversary(date(2025, 7, 4)) == date(2026, 7, 4)
        assert long_term_anniversary(date(2024, 2, 29)) == date(2025, 2, 28)
        assert is_long_term_holding(date(2025, 7, 4), date(2026, 7, 4)) is False
        assert is_long_term_holding(date(2025, 7, 4), date(2026, 7, 5)) is True

    def test_days_until_long_term_counts_to_the_day_after_the_anniversary(self):
        lot = self._lot(date(2025, 2, 5))
        assert lot.days_until_long_term(date(2025, 2, 5)) == 366  # 2026-02-06
        assert lot.days_until_long_term(date(2026, 2, 5)) == 1    # tomorrow
        assert lot.days_until_long_term(date(2026, 2, 6)) is None

    def test_days_until_long_term_across_a_leap_day(self):
        lot = self._lot(date(2024, 2, 28))
        assert lot.days_until_long_term(date(2024, 2, 28)) == 367
        assert lot.days_until_long_term(date(2025, 2, 28)) == 1

    def test_days_until_long_term_returns_none_when_long_term(self):
        lot = self._lot(date(2024, 1, 1))
        assert lot.days_until_long_term(date(2025, 6, 1)) is None


class TestCash:
    """Tests for Cash dataclass."""

    def test_cash_with_usd_currency(self):
        """Cash can be created with USD currency."""
        cash = Cash(currency="USD", amount=Decimal("10000"))
        assert cash.currency == "USD"
        assert cash.amount == Decimal("10000")

    def test_cash_float_conversion(self):
        """Cash can be converted to float."""
        cash = Cash(currency="USD", amount=Decimal("12345.67"))
        assert float(cash) == 12345.67

    def test_cash_format_string(self):
        """Cash can be used in f-strings with format specs."""
        cash = Cash(currency="USD", amount=Decimal("12345.67"))
        assert f"{cash:,.2f}" == "12,345.67"
        assert f"{cash:.0f}" == "12346"

    def test_cash_format_no_spec(self):
        """Cash formats to string without spec."""
        cash = Cash(currency="USD", amount=Decimal("12345.67"))
        assert f"{cash}" == "12345.67"

    def test_cash_usd_alias(self):
        """Cash.usd is an alias for amount."""
        cash = Cash(currency="USD", amount=Decimal("12345.67"))
        assert cash.usd == cash.amount

    def test_cash_add_decimal(self):
        """Cash + Decimal returns Decimal."""
        cash = Cash(currency="USD", amount=Decimal("100"))
        result = cash + Decimal("50")
        assert result == Decimal("150")
        assert isinstance(result, Decimal)

    def test_cash_radd_decimal(self):
        """Decimal + Cash returns Decimal."""
        cash = Cash(currency="USD", amount=Decimal("100"))
        result = Decimal("50") + cash
        assert result == Decimal("150")
        assert isinstance(result, Decimal)

    def test_cash_add_cash(self):
        """Cash + Cash returns Decimal."""
        cash1 = Cash(currency="USD", amount=Decimal("100"))
        cash2 = Cash(currency="USD", amount=Decimal("50"))
        result = cash1 + cash2
        assert result == Decimal("150")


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
        assert realized.is_long_term() is True  # sold after the anniversary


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

    def test_portfolio_float_conversion(self):
        """Portfolio can be converted to float (total_value)."""
        cash = Cash(currency="USD", amount=Decimal("5000"))
        lot = TaxLot(
            symbol="VTI",
            quantity=Decimal("10"),
            cost_basis=Decimal("1000"),
            open_date=date(2024, 1, 1),
            market_price=Decimal("150"),
            holding_period_date=date(2024, 1, 1),
        )
        portfolio = Portfolio(
            lots=(lot,),
            cash=cash,
            realized_trades=(),
            dividends=(),
            export_date=date(2024, 6, 1),
        )
        # 10 * 150 + 5000 = 6500
        assert float(portfolio) == 6500.0

    def test_portfolio_format_string(self):
        """Portfolio can be used in f-strings with format specs."""
        cash = Cash(currency="USD", amount=Decimal("5000"))
        lot = TaxLot(
            symbol="VTI",
            quantity=Decimal("10"),
            cost_basis=Decimal("1000"),
            open_date=date(2024, 1, 1),
            market_price=Decimal("150"),
            holding_period_date=date(2024, 1, 1),
        )
        portfolio = Portfolio(
            lots=(lot,),
            cash=cash,
            realized_trades=(),
            dividends=(),
            export_date=date(2024, 6, 1),
        )
        assert f"{portfolio:,.2f}" == "6,500.00"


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
