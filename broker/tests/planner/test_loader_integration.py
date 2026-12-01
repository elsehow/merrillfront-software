"""Integration tests for CSV loader against realistic IBKR Flex Query exports.

Uses independently invented observations in the IBKR export format:
multi-section positions (cash + positions + trailing FX data),
multi-section realized (summary + detail rows + dividend section).
"""

from datetime import date
from decimal import Decimal
from pathlib import Path

import pytest

from src.planner.loader import ParseError, load_portfolio

FIXTURES = Path(__file__).parent / "fixtures"


class TestFixtureLoading:
    """End-to-end tests against fixture CSVs."""

    def test_loads_positions_and_cash(self):
        portfolio = load_portfolio(FIXTURES / "positions.csv", FIXTURES / "realized.csv")

        assert portfolio.cash.currency == "USD"
        assert portfolio.cash.amount == Decimal("123.45")

    def test_correct_lot_count(self):
        """Loads only STK rows, skips OPT."""
        portfolio = load_portfolio(FIXTURES / "positions.csv", FIXTURES / "realized.csv")

        symbols = [lot.symbol for lot in portfolio.lots]
        assert "AAPL" in symbols
        assert "VTI" in symbols
        assert "BND" in symbols
        assert "MSFT" in symbols
        # OPT row should be skipped
        assert all("SPY" not in s for s in symbols)

    def test_lot_count_includes_multiple_lots_per_symbol(self):
        """AAPL has 2 lots with different dates."""
        portfolio = load_portfolio(FIXTURES / "positions.csv", FIXTURES / "realized.csv")

        aapl_lots = [lot for lot in portfolio.lots if lot.symbol == "AAPL"]
        assert len(aapl_lots) == 2
        assert aapl_lots[0].quantity == Decimal("4")
        assert aapl_lots[1].quantity == Decimal("3")

    def test_lot_fields_parsed_correctly(self):
        portfolio = load_portfolio(FIXTURES / "positions.csv", FIXTURES / "realized.csv")

        vti = next(lot for lot in portfolio.lots if lot.symbol == "VTI")
        assert vti.quantity == Decimal("10")
        assert vti.market_price == Decimal("30")
        assert vti.cost_basis == Decimal("250")
        assert vti.open_date == date(2002, 1, 1)

    def test_realized_trades_skip_summary_rows(self):
        """Only detail rows (no TradeID, with OpenDateTime) are loaded."""
        portfolio = load_portfolio(FIXTURES / "positions.csv", FIXTURES / "realized.csv")

        # AAPL has 2 detail rows, MSFT has 1
        assert len(portfolio.realized_trades) == 3

        # All should have open_date set
        for trade in portfolio.realized_trades:
            assert trade.open_date is not None

    def test_realized_trade_fields(self):
        portfolio = load_portfolio(FIXTURES / "positions.csv", FIXTURES / "realized.csv")

        aapl_trades = [t for t in portfolio.realized_trades if t.symbol == "AAPL"]
        assert len(aapl_trades) == 2
        assert aapl_trades[0].trade_date == date(2026, 1, 4)
        assert aapl_trades[0].cost_basis == Decimal("24")
        assert aapl_trades[0].realized_pnl == Decimal("-4.5")

    def test_dividends_loaded(self):
        """Dividend section parsed, non-dividend rows skipped."""
        portfolio = load_portfolio(FIXTURES / "positions.csv", FIXTURES / "realized.csv")

        assert len(portfolio.dividends) == 3  # VTI, BND, AAPL (not withholding tax)
        symbols = {d.symbol for d in portfolio.dividends}
        assert symbols == {"VTI", "BND", "AAPL"}

    def test_dividend_fields(self):
        portfolio = load_portfolio(FIXTURES / "positions.csv", FIXTURES / "realized.csv")

        vti_div = next(d for d in portfolio.dividends if d.symbol == "VTI")
        assert vti_div.amount == Decimal("5")
        assert vti_div.per_share == Decimal("0.5")
        assert vti_div.date == date(2026, 1, 5)


class TestErrorHandling:
    """Tests for clear error messages on malformed CSVs."""

    def test_missing_position_columns(self, tmp_path):
        pos = tmp_path / "pos.csv"
        pos.write_text(
            '"CurrencyPrimary","EndingCash","EndingCashSecurities","EndingCashCommodities"\n'
            '"USD","5000","5000","0"\n'
            '"Symbol","Quantity","MarkPrice"\n'
            '"AAPL","10","150.00"\n'
        )
        real = tmp_path / "real.csv"
        real.write_text(
            '"Symbol","TradeID","TradeDate","Quantity","TradePrice","Proceeds",'
            '"IBCommission","IBCommissionCurrency","Open/CloseIndicator",'
            '"CostBasis","FifoPnlRealized","OpenDateTime"\n'
        )

        with pytest.raises(ParseError, match="Missing columns in positions"):
            load_portfolio(pos, real)

    def test_missing_trade_columns(self, tmp_path):
        pos = tmp_path / "pos.csv"
        pos.write_text(
            '"CurrencyPrimary","EndingCash","EndingCashSecurities","EndingCashCommodities"\n'
            '"USD","5000","5000","0"\n'
            '"Symbol","Quantity","MarkPrice","PositionValue","CostBasisMoney",'
            '"FifoPnlUnrealized","OpenDateTime","AssetClass","HoldingPeriodDateTime"\n'
        )
        real = tmp_path / "real.csv"
        real.write_text('"Symbol","TradeDate"\n"AAPL","20260101"\n')

        with pytest.raises(ParseError, match="Missing columns in realized trades"):
            load_portfolio(pos, real)

    def test_missing_cash_raises(self, tmp_path):
        pos = tmp_path / "pos.csv"
        pos.write_text(
            '"Symbol","Quantity","MarkPrice","PositionValue","CostBasisMoney",'
            '"FifoPnlUnrealized","OpenDateTime","AssetClass","HoldingPeriodDateTime"\n'
            '"AAPL","10","150","1500","1000","500","20250101","STK","20250101"\n'
        )
        real = tmp_path / "real.csv"
        real.write_text(
            '"Symbol","TradeID","TradeDate","Quantity","TradePrice","Proceeds",'
            '"IBCommission","IBCommissionCurrency","Open/CloseIndicator",'
            '"CostBasis","FifoPnlRealized","OpenDateTime"\n'
        )

        with pytest.raises(ParseError, match="No cash balance"):
            load_portfolio(pos, real)

    def test_empty_positions_file(self, tmp_path):
        pos = tmp_path / "pos.csv"
        pos.write_text("")
        real = tmp_path / "real.csv"
        real.write_text(
            '"Symbol","TradeID","TradeDate","Quantity","TradePrice","Proceeds",'
            '"IBCommission","IBCommissionCurrency","Open/CloseIndicator",'
            '"CostBasis","FifoPnlRealized","OpenDateTime"\n'
        )

        with pytest.raises(ParseError, match="No cash balance"):
            load_portfolio(pos, real)
