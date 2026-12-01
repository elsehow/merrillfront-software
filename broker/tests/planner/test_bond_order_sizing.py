from dataclasses import replace
from decimal import Decimal as D
from types import SimpleNamespace

import pytest

from src.planner.optimizer.trade_plan import BuyAction
from src.planner.optimizer.types import BuyOrder
from src.planner.views import _preserve_bond_floor
from tests.planner.test_views import _make_plan


def fixture():
    config = SimpleNamespace(min_commission=D('.35'), commission_per_share=D('.0035'))
    plan = replace(_make_plan([], [BuyAction('BOND', 'Bonds', 1000), BuyAction('STOCK', 'US', 500)]),
                   post_trade_allocation={'Bonds': 4000}, cashflow_bond_floor=4000)
    orders = [BuyOrder('BOND', 'Bonds', 49, D(20), D('20.40'), D('999.60')),
              BuyOrder('STOCK', 'US', 12, D(40), D('40.80'), D('489.60'))]
    return plan, orders, config


def test_limit_buffer_shortfall_is_funded_without_exceeding_solver_budget():
    plan, orders, config = fixture()
    result = _preserve_bond_floor(plan, orders, config)
    assert 3000 + sum(o.price * o.shares for o in result if o.asset_class == 'Bonds') >= D(4000)
    assert sum(o.dollars + max(config.min_commission, config.commission_per_share * o.shares) for o in result) <= D(1500)
    assert result[1].shares < orders[1].shares
    assert {o.symbol for o in result} == {o.symbol for o in orders}
    assert orders[0].shares == 49


def test_unfundable_floor_still_fails_closed():
    plan, orders, config = fixture()
    plan = replace(plan, buys=plan.buys[:1])
    with pytest.raises(ValueError, match='cash reserve'):
        _preserve_bond_floor(plan, orders[:1], config)


def test_no_floor_leaves_sizing_unchanged():
    plan, orders, config = fixture()
    assert _preserve_bond_floor(replace(plan, cashflow_bond_floor=0), orders, config) == orders
