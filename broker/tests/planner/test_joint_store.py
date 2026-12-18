"""Retained broker objects survive strict JSON, and the software identity binds every planner module."""
from dataclasses import asdict, replace
from datetime import date
from decimal import Decimal as D
import json

import pytest

from src.planner import joint_store as store
from src.planner.optimizer.trade_plan import BuyAction, TradePlan
from src.planner.optimizer.types import BuyOrder
from tests.planner.test_plan_review import fixture


def retained():
    plan, _ = fixture()
    plan = replace(plan, buys=(BuyAction('VGSH', 'Bonds', 2000., (('Bonds', D(1)),), quantity=40),),
                   tax_scenarios={'provenance': 'fixture', 'precise': D('1.01234567890123456789')},
                   deferred_for_lt=(('OLD', '2027-01-02'),), planning_warnings=('a warning',))
    orders = [BuyOrder('VGSH', 'Bonds', 40, D(50), D('50.10'), D(2004), date.today().isoformat())]
    return plan, orders


def test_plan_and_orders_roundtrip_through_strict_json_with_exact_decimals():
    plan, orders = retained()
    text = json.dumps(dict(plan=asdict(plan), orders=[asdict(o) for o in orders]),
                      default=store.decimal_json, allow_nan=False)
    value = json.loads(text, object_hook=store.restore_decimal)
    restored = store.construct(TradePlan, value['plan'])
    assert restored == plan and restored.tax_scenarios['precise'].as_tuple() == plan.tax_scenarios['precise'].as_tuple()
    assert [store.construct(BuyOrder, row) for row in value['orders']] == orders
    assert restored.deferred_for_lt == (('OLD', '2027-01-02'),)


def test_unsupported_values_and_schemas_are_refused():
    plan, orders = retained()
    with pytest.raises(TypeError, match='nonfinite'):
        json.dumps(D('NaN'), default=store.decimal_json)
    with pytest.raises(ValueError, match='Invalid decimal'):
        store.restore_decimal({'$decimal': '1', 'other': 2})
    with pytest.raises(ValueError, match='Nonfinite decimal'):
        store.restore_decimal({'$decimal': 'Infinity'})
    row = asdict(orders[0])
    with pytest.raises(ValueError, match='Unsupported broker object schema'):
        store.construct(BuyOrder, {**row, 'extra': 1})
    with pytest.raises(ValueError, match='Unsupported broker object schema'):
        store.construct(BuyOrder, {k: v for k, v in row.items() if k != 'shares'})


def test_installed_planner_and_new_modules_are_bound(tmp_path, monkeypatch):
    package = tmp_path / 'installed' / 'planner'
    package.mkdir(parents=True)
    module = package / 'joint_store.py'
    module.write_text('# invented installed planner')
    extra = tmp_path / 'broker.py'
    extra.write_text('fixture source')
    monkeypatch.setattr(store, '__file__', str(module))
    files = store.sources([extra])
    assert files[str(module.resolve())] == store.sha(module)
    assert files[str(extra.resolve())] == store.sha(extra)

    # A module installed beside the first changes the identity of the software.
    (package / 'orders.py').write_text('# newly installed module')
    assert store.sources([extra]).keys() > files.keys()
