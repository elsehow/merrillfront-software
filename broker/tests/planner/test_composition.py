"""Invented adapter inputs: same lot marks and cash reach the native boundary."""
from datetime import date
from decimal import Decimal
from dataclasses import replace
import pytest

from src.planner.composition import marked_holdings
from src.planner.types import Cash, Portfolio, TaxLot


def portfolio():
    lot = TaxLot('INVENTED', Decimal('3'), Decimal('10'), date(2025, 1, 1),
                 Decimal('12.345'), date(2025, 1, 1))
    return Portfolio((lot,), Cash('USD', Decimal('20.50')), (), (), date(2026, 10, 5))


def test_multiple_account_values_conserve_existing_portfolio_marks():
    accounts = [portfolio(), portfolio()]
    holdings = marked_holdings(accounts, {'INVENTED': 'Equity'})
    assert sum(Decimal(h['value_usd']) for h in holdings) == sum(p.total_value for p in accounts)
    assert holdings[0]['value_usd'] == '37.035'
    assert holdings[1]['asset_class'] == 'Cash'


def test_unknown_class_and_unconverted_account_are_rejected():
    with pytest.raises(ValueError, match='classification'):
        marked_holdings([portfolio()], {})
    with pytest.raises(ValueError, match='USD'):
        marked_holdings([replace(portfolio(), cash=Cash('CAD', Decimal('100')))], {'INVENTED': 'Equity'})
