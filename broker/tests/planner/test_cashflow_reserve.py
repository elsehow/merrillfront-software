"""Dated funding requests: what the shared Rust reviewer sells to cover future bills."""

from datetime import date, timedelta
from decimal import Decimal
from types import SimpleNamespace

import pytest

from src.planner.config import FutureCashNeed
from src.planner.optimizer.cashflow_reserve import future_sales

TODAY = date(2026, 1, 10)


def _flow(amount, days):
    return FutureCashNeed(name="Invented", amount=Decimal(amount), target_date=TODAY + timedelta(days=days))


def sales(needs, inflows=(), cash=0, minimum=0):
    portfolio = SimpleNamespace(cash=SimpleNamespace(usd_balance=Decimal(cash)))
    config = SimpleNamespace(future_cash_needs=tuple(map(lambda row: _flow(*row), needs)),
                             expected_cash_inflows=tuple(map(lambda row: _flow(*row), inflows)),
                             min_cash_reserve=Decimal(minimum))
    return future_sales(portfolio, config, TODAY)


def test_no_future_needs_schedule_no_sales():
    assert sales([]) == (0, ())


@pytest.mark.parametrize("needs,inflows,cash,minimum,total", [
    ([("800", 10)], [], 0, 0, 800),
    ([("800", 10)], [], 1000, 0, 0),
    ([("800", 10)], [], 1000, 500, 300),
    ([("800", 10)], [("500", 5)], 0, 0, 300),
    ([("800", 10)], [("500", 20)], 0, 0, 800),
    ([("300", 10), ("800", 20)], [], 0, 0, 1100),
])
def test_cash_above_the_minimum_and_earlier_inflows_come_before_sales(needs, inflows, cash, minimum, total):
    assert sales(needs, inflows, cash, minimum)[0] == Decimal(total)


def test_each_sale_is_dated_by_the_bill_it_covers():
    total, scheduled = sales([("300", 10), ("800", 20)])
    assert total == 1100
    assert scheduled == ((TODAY + timedelta(days=10), Decimal(300)), (TODAY + timedelta(days=20), Decimal(800)))
