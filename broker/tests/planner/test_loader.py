"""Tests for Flex Query CSV loader."""

from datetime import date
from decimal import Decimal

import pytest

from src.planner.loader import ParseError, load_portfolio
from src.planner.types import Cash, RealizedTrade, TaxLot


class TestLoadPortfolio:
    """Tests for load_portfolio function."""

    def test_loads_cash_balance(self, tmp_path):
        """Extracts USD cash balance from positions CSV."""
        positions_csv = tmp_path / "positions.csv"
        positions_csv.write_text(
            '"CurrencyPrimary","EndingCash","EndingCashSecurities","EndingCashCommodities"\n'
            '"USD","12345.67","12345.67","0"\n'
            '"Symbol","Quantity","MarkPrice","PositionValue","CostBasisMoney","FifoPnlUnrealized","OpenDateTime","AssetClass","HoldingPeriodDateTime"\n'
        )

        realized_csv = tmp_path / "realized.csv"
        realized_csv.write_text(
            "Symbol,TradeDate,Quantity,TradePrice,Proceeds,CostBasis,FifoPnlRealized,OpenDateTime,Open/CloseIndicator,IBCommission\n"
        )

        portfolio = load_portfolio(positions_csv, realized_csv)

        assert portfolio.cash == Cash(
            currency="USD",
            amount=Decimal("12345.67"),
            balances=(("USD", Decimal("12345.67")),),
        )

    def test_multi_currency_cash_uses_base_summary_total(self, tmp_path):
        """Foreign balances count in valuation, but only USD funds USD orders.

        IBKR's BASE_SUMMARY row is the cross-currency total already converted
        to the base currency, so it — not the USD row — is the account's cash.
        """
        positions_csv = tmp_path / "positions.csv"
        positions_csv.write_text(
            '"CurrencyPrimary","EndingCash","EndingCashSecurities","EndingCashCommodities"\n'
            '"BASE_SUMMARY","450.50","450.50","0"\n'
            '"CAD","500.00","500.00","0"\n'
            '"USD","100.50","100.50","0"\n'
            '"Symbol","Quantity","MarkPrice","PositionValue","CostBasisMoney","FifoPnlUnrealized","OpenDateTime","AssetClass","HoldingPeriodDateTime"\n'
        )
        realized_csv = tmp_path / "realized.csv"
        realized_csv.write_text(
            "Symbol,TradeDate,Quantity,TradePrice,Proceeds,CostBasis,FifoPnlRealized,OpenDateTime,Open/CloseIndicator,IBCommission\n"
        )

        cash = load_portfolio(positions_csv, realized_csv).cash

        assert cash.amount == Decimal("450.50")
        assert cash.usd_balance == Decimal("100.50")
        assert cash.balances == (
            ("CAD", Decimal("500.00")),
            ("USD", Decimal("100.50")),
        )
        assert cash.foreign == (("CAD", Decimal("500.00")),)

    def test_falls_back_to_usd_row_without_base_summary(self, tmp_path):
        """Single-currency exports have no BASE_SUMMARY row."""
        positions_csv = tmp_path / "positions.csv"
        positions_csv.write_text(
            '"CurrencyPrimary","EndingCash","EndingCashSecurities","EndingCashCommodities"\n'
            '"USD","500.00","500.00","0"\n'
            '"Symbol","Quantity","MarkPrice","PositionValue","CostBasisMoney","FifoPnlUnrealized","OpenDateTime","AssetClass","HoldingPeriodDateTime"\n'
        )
        realized_csv = tmp_path / "realized.csv"
        realized_csv.write_text(
            "Symbol,TradeDate,Quantity,TradePrice,Proceeds,CostBasis,FifoPnlRealized,OpenDateTime,Open/CloseIndicator,IBCommission\n"
        )

        cash = load_portfolio(positions_csv, realized_csv).cash

        assert cash.amount == Decimal("500.00")
        assert cash.foreign == ()

    def test_loads_tax_lots(self, tmp_path):
        """Creates TaxLot for each position row."""
        positions_csv = tmp_path / "positions.csv"
        positions_csv.write_text(
            '"CurrencyPrimary","EndingCash","EndingCashSecurities","EndingCashCommodities"\n'
            '"USD","5000.00","5000.00","0"\n'
            '"Symbol","Quantity","MarkPrice","PositionValue","CostBasisMoney","FifoPnlUnrealized","OpenDateTime","AssetClass","HoldingPeriodDateTime"\n'
            '"AAPL","10","150.00","1500.00","1000.00","500.00","20230315","STK","20230315"\n'
            '"VTI","25","250.00","6250.00","5000.00","1250.00","20240101","STK","20240101"\n'
        )

        realized_csv = tmp_path / "realized.csv"
        realized_csv.write_text(
            "Symbol,TradeDate,Quantity,TradePrice,Proceeds,CostBasis,FifoPnlRealized,OpenDateTime,Open/CloseIndicator,IBCommission\n"
        )

        portfolio = load_portfolio(positions_csv, realized_csv)

        assert len(portfolio.lots) == 2

        # Check first lot (AAPL)
        aapl_lot = portfolio.lots[0]
        assert aapl_lot.symbol == "AAPL"
        assert aapl_lot.quantity == Decimal("10")
        assert aapl_lot.cost_basis == Decimal("1000.00")
        assert aapl_lot.open_date == date(2023, 3, 15)
        assert aapl_lot.market_price == Decimal("150.00")
        assert aapl_lot.holding_period_date == date(2023, 3, 15)

        # Check second lot (VTI)
        vti_lot = portfolio.lots[1]
        assert vti_lot.symbol == "VTI"
        assert vti_lot.quantity == Decimal("25")
        assert vti_lot.cost_basis == Decimal("5000.00")
        assert vti_lot.open_date == date(2024, 1, 1)
        assert vti_lot.market_price == Decimal("250.00")
        assert vti_lot.holding_period_date == date(2024, 1, 1)

    def test_loads_realized_trades(self, tmp_path):
        """Loads only detail rows (no TradeID, with OpenDateTime), skips summary rows."""
        positions_csv = tmp_path / "positions.csv"
        positions_csv.write_text(
            '"CurrencyPrimary","EndingCash","EndingCashSecurities","EndingCashCommodities"\n'
            '"USD","10000.00","10000.00","0"\n'
            '"Symbol","Quantity","MarkPrice","PositionValue","CostBasisMoney","FifoPnlUnrealized","OpenDateTime","AssetClass","HoldingPeriodDateTime"\n'
        )

        realized_csv = tmp_path / "realized.csv"
        realized_csv.write_text(
            "Symbol,TradeID,TradeDate,Quantity,TradePrice,Proceeds,CostBasis,FifoPnlRealized,OpenDateTime,Open/CloseIndicator,IBCommission\n"
            "VTI,12345,20250115,-10,250.00,2500.00,2000.00,500.00,,C,-1.00\n"
            "VTI,,20250115,10,250.00,,2000.00,500.00,20230601,C,\n"
            "AAPL,67890,20250120,-5,175.00,875.00,750.00,125.00,,C,-0.50\n"
            "AAPL,,20250120,5,175.00,,750.00,125.00,20240301,C,\n"
        )

        portfolio = load_portfolio(positions_csv, realized_csv)

        # Only detail rows (no TradeID, with OpenDateTime) should be loaded
        assert len(portfolio.realized_trades) == 2

        # Check first detail row (VTI)
        vti_trade = portfolio.realized_trades[0]
        assert vti_trade.symbol == "VTI"
        assert vti_trade.trade_date == date(2025, 1, 15)
        assert vti_trade.quantity == Decimal("10")
        assert vti_trade.realized_pnl == Decimal("500.00")
        assert vti_trade.open_date == date(2023, 6, 1)
        assert vti_trade.is_long_term() is True  # sold after the anniversary

        # Check second detail row (AAPL)
        aapl_trade = portfolio.realized_trades[1]
        assert aapl_trade.symbol == "AAPL"
        assert aapl_trade.trade_date == date(2025, 1, 20)
        assert aapl_trade.quantity == Decimal("5")
        assert aapl_trade.realized_pnl == Decimal("125.00")
        assert aapl_trade.open_date == date(2024, 3, 1)
        assert aapl_trade.is_long_term() is False  # sold within a year

    def test_raises_on_missing_cash(self, tmp_path):
        """Raises ParseError if no USD cash found in positions CSV."""
        positions_csv = tmp_path / "positions.csv"
        positions_csv.write_text(
            '"Symbol","Quantity","MarkPrice","PositionValue","CostBasisMoney","FifoPnlUnrealized","OpenDateTime","AssetClass","HoldingPeriodDateTime"\n'
            '"AAPL","10","150.00","1500.00","1000.00","500.00","20230315","STK","20230315"\n'
        )

        realized_csv = tmp_path / "realized.csv"
        realized_csv.write_text(
            "Symbol,TradeDate,Quantity,TradePrice,Proceeds,CostBasis,FifoPnlRealized,OpenDateTime,Open/CloseIndicator,IBCommission\n"
        )

        with pytest.raises(ParseError, match="No cash balance found"):
            load_portfolio(positions_csv, realized_csv)

    def test_skips_non_stock_asset_classes(self, tmp_path):
        """Skips rows where AssetClass is not STK."""
        positions_csv = tmp_path / "positions.csv"
        positions_csv.write_text(
            '"CurrencyPrimary","EndingCash","EndingCashSecurities","EndingCashCommodities"\n'
            '"USD","5000.00","5000.00","0"\n'
            '"Symbol","Quantity","MarkPrice","PositionValue","CostBasisMoney","FifoPnlUnrealized","OpenDateTime","AssetClass","HoldingPeriodDateTime"\n'
            '"AAPL","10","150.00","1500.00","1000.00","500.00","20230315","STK","20230315"\n'
            '"SPY 250117C00600000","1","5.50","550.00","400.00","150.00","20240601","OPT","20240601"\n'
        )

        realized_csv = tmp_path / "realized.csv"
        realized_csv.write_text(
            "Symbol,TradeDate,Quantity,TradePrice,Proceeds,CostBasis,FifoPnlRealized,OpenDateTime,Open/CloseIndicator,IBCommission\n"
        )

        portfolio = load_portfolio(positions_csv, realized_csv)

        # Only AAPL should be loaded, not the option
        assert len(portfolio.lots) == 1
        assert portfolio.lots[0].symbol == "AAPL"

    def test_skips_position_header_row(self, tmp_path):
        """Skips the intermediate header row in positions section."""
        positions_csv = tmp_path / "positions.csv"
        positions_csv.write_text(
            '"CurrencyPrimary","EndingCash","EndingCashSecurities","EndingCashCommodities"\n'
            '"USD","5000.00","5000.00","0"\n'
            '"Symbol","Quantity","MarkPrice","PositionValue","CostBasisMoney","FifoPnlUnrealized","OpenDateTime","AssetClass","HoldingPeriodDateTime"\n'
            '"AAPL","10","150.00","1500.00","1000.00","500.00","20230315","STK","20230315"\n'
        )

        realized_csv = tmp_path / "realized.csv"
        realized_csv.write_text(
            "Symbol,TradeDate,Quantity,TradePrice,Proceeds,CostBasis,FifoPnlRealized,OpenDateTime,Open/CloseIndicator,IBCommission\n"
        )

        portfolio = load_portfolio(positions_csv, realized_csv)

        # Should have 1 lot (AAPL), not treating header row as data
        assert len(portfolio.lots) == 1
        assert portfolio.lots[0].symbol == "AAPL"
