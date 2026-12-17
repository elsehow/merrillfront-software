from dataclasses import replace
from decimal import Decimal as D

import pytest

from src.planner.optimizer.trade_plan import BuyAction
from src.planner.orders import compute_buy_orders
from tests.planner.test_optimizer import _config
from tests.planner.test_optimizer_stages import _lot, _portfolio
from tests.planner.test_orders import _make_plan


def fixture():
    config = _config(buy_limit_buffer=D('.02'), estimated_spread_pct=D(0))
    plan = replace(_make_plan([], [BuyAction('BOND', 'Bonds', 1000), BuyAction('STOCK', 'US', 500)]),
                   post_trade_allocation={'Bonds': 4000, 'US': 500}, cashflow_bond_floor=4000)
    portfolio = _portfolio([_lot('BOND', 150, 3000, 20), _lot('STOCK', 10, 400, 40)], cash=1500)
    return plan, portfolio, config


def test_limit_buffer_shortfall_is_funded_without_exceeding_solver_budget():
    plan, portfolio, config = fixture()
    result = compute_buy_orders(plan, portfolio, config)
    assert [(o.symbol, o.shares) for o in result] == [('BOND', 50), ('STOCK', 11)]
    assert 3000 + result[0].price * result[0].shares == 4000
    assert sum(o.dollars + max(config.min_commission, config.commission_per_share * o.shares)
               for o in result) <= 1500


def test_unfundable_floor_still_fails_closed():
    plan, portfolio, config = fixture()
    plan = replace(plan, buys=plan.buys[:1])
    with pytest.raises(ValueError, match='cash reserve'):
        compute_buy_orders(plan, portfolio, config)


def test_without_floor_manual_proposal_preserves_symbol_sizing():
    plan, portfolio, config = fixture()
    result = compute_buy_orders(replace(plan, cashflow_bond_floor=0), portfolio, config)
    assert [(o.symbol, o.shares) for o in result] == [('BOND', 48), ('STOCK', 12)]


@pytest.mark.parametrize(('mark', 'limit'), [('10.005', '10.00'), ('10.015', '10.02')])
def test_fitter_uses_half_even_limit_and_carries_quote_provenance(mark, limit):
    plan = _make_plan([], [BuyAction('FUND', 'US', 32)])
    portfolio = replace(_portfolio([_lot('FUND', 1, 10, D(mark))], cash=32),
                        price_as_of='2026-04-04')
    config = _config(buy_limit_buffer=D(0), estimated_spread_pct=D(0))
    order, = compute_buy_orders(plan, portfolio, config)
    assert (order.price, order.limit_price, order.shares, order.dollars) == (
        D(mark), D(limit), 3, 3 * D(limit))
    assert order.quote_as_of == portfolio.price_as_of
