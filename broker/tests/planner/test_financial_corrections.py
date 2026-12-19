"""Independent counterexamples from the September 2026 financial review."""

from dataclasses import replace
from datetime import date
from decimal import Decimal as D

import pytest

from src.planner.income import compute_dividend_view
from src.planner.loader import ParseError, load_portfolio
from src.planner.types import Cash, DividendPayment, Portfolio, TaxLot


def book(cash=100000):
    lots = tuple(TaxLot(s, D(500), D(50000), date(2020, 1, 1), D(100), date(2020, 1, 1))
                 for s in ("VTI", "VGSH"))
    return Portfolio(lots, Cash("USD", D(cash)), (), (), date(2026, 9, 3))


def test_realized_holding_period_survives_ingestion(tmp_path):
    path = tmp_path / 'realized.csv'
    path.write_text('Symbol,TradeDate,Quantity,FifoPnlRealized,CostBasis,OpenDateTime,HoldingPeriodDateTime\nVTI,20260903,-100,10000,10000,20260601,20240101\n')
    positions = tmp_path / 'positions.csv'
    positions.write_text('CurrencyPrimary,EndingCash\nUSD,0\n')
    trades = load_portfolio(positions, path).realized_trades
    assert trades[0].open_date == date(2026, 6, 1)
    assert trades[0].holding_period_date == date(2024, 1, 1)


def test_foreign_security_is_rejected_instead_of_misvalued(tmp_path):
    path = tmp_path / 'positions.csv'
    path.write_text('CurrencyPrimary,EndingCash\nUSD,0\nSymbol,Quantity,MarkPrice,CostBasisMoney,OpenDateTime,HoldingPeriodDateTime,CurrencyPrimary,FXRateToBase\nXIC,100,100,8000,20240101,20240101,CAD,.75\n')
    realized = tmp_path / 'realized.csv'
    realized.write_text('Symbol,TradeDate,Quantity,FifoPnlRealized,CostBasis,OpenDateTime\n')
    with pytest.raises(ParseError, match='CAD'):
        load_portfolio(path, realized)


def test_unknown_distributions_are_not_automatically_qualified():
    portfolio = replace(book(), dividends=(
        DividendPayment('VGSH', date(2026, 7, 1), D(1000), D(1)),
        DividendPayment('VTI', date(2026, 7, 1), D(1000), D(1), 'qualified'),
    ))
    view = compute_dividend_view(portfolio)
    assert view.projected_qualified == view.projected_eoy / 2
    assert view.unclassified == view.projected_eoy / 2
