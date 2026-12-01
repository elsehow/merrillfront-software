"""Bridge contracts; financial arithmetic is tested once in Merrillfront."""
from dataclasses import replace
from datetime import date
from decimal import Decimal as D
from types import SimpleNamespace
import json
import hashlib

import pytest

from src.planner import clock, household_scoring as simulation
from src.planner.config import SymbolMapping
from src.planner.optimizer.trade_plan import SellAction, BuyAction
from src.planner.types import Cash, TaxLot
from tests.planner.test_joint_tax_model import model


def fixture():
    lot = TaxLot('VTI', D(100), D(8000), date(2020, 1, 1), D(100), date(2020, 1, 1))
    portfolio = SimpleNamespace(lots=[lot], cash=Cash('USD', D(2000)))
    tax = replace(model(), ca_gain_per_lot={0: -3000})
    mapping = SymbolMapping({'VTI': {'US': D(1)}, 'VGSH': {'Bonds': D(1)}}, {}, True)
    plan = SimpleNamespace(sells=[SellAction('VTI', 'US', 5000, 1000, 0, 'sell', 50)],
                           buys=[BuyAction('VGSH', 'Bonds', 4000, quantity=80)], transaction_cost=5)
    request = simulation.make_request(portfolio, tax, {'with': plan}, 'broker', '2026-10-05', 'a'*64)
    return request, tax


def test_wire_preserves_specific_fraction_native_basis_and_fees():
    request, _ = fixture()
    assert request['schema_version'] == 2
    assert request['lots'][0]['quantity'] == 100
    assert request['lots'][0]['basis_usd'] == 8000
    assert request['lots'][0]['basis_cad'] == pytest.approx(16700)
    assert request['candidates'][0]['sales'] == [{'lot': 0, 'fraction': .5}]
    assert request['candidates'][0]['fees_usd'] == 5
    assert request['candidates'][0]['buys'][0]['value_usd'] == 4000
    assert request['candidates'][0]['buys'][0]['quantity'] == 80


def test_retired_policy_has_no_fallback_even_when_binary_is_missing(monkeypatch, tmp_path):
    from src.planner.merrillfront_trades import module
    config = tmp_path/'config'
    config.mkdir()
    (config/'household_trade_trial.json').write_text(json.dumps(dict(strategy='tpawg-with-housing')))
    monkeypatch.setattr(module('scoring'), 'ROOT', tmp_path)
    monkeypatch.setenv('MERRILLFRONT_SCORE_BIN', str(tmp_path/'missing'))
    with pytest.raises(ValueError, match='Legacy household scoring is retired'):
        simulation.evaluate({}, tmp_path/'plan.yaml')


def test_finalized_trade_marks_are_not_silently_repaired():
    lot = TaxLot('VTI', D(100), D(8000), date(2020,1,1), D(100), date(2020,1,1))
    portfolio = SimpleNamespace(lots=[lot],cash=Cash('USD', D(2000)))
    plan = SimpleNamespace(sells=[SellAction('VTI','US',9000,1000,0,'sell',50)],buys=[],transaction_cost=0)
    with pytest.raises(ValueError,match='finalized trade marks'):
        simulation.make_request(portfolio, replace(model(), ca_gain_per_lot={0:0}), {'with':plan}, 'broker','2026-10-05','a'*64)


def test_unfinalized_buy_quantities_cannot_enter_native_scoring():
    portfolio = SimpleNamespace(lots=[], cash=Cash('USD', D(2000)))
    plan = SimpleNamespace(sells=[], buys=[BuyAction('VGSH', 'Bonds', 1000)], transaction_cost=0)
    with pytest.raises(ValueError, match='finalized buy share quantities'):
        simulation.make_request(portfolio, model(), {'proposal': plan}, 'broker', '2026-10-05', 'a'*64)


def test_native_cash_is_usd_custody_not_cross_currency_valuation():
    _, tax = fixture()
    portfolio = SimpleNamespace(lots=[], cash=None)
    plan = SimpleNamespace(sells=[], buys=[], transaction_cost=0)
    portfolio.cash = Cash('USD', D(2200), balances=(('USD', D(2000)), ('CAD', D(300))))
    request = simulation.make_request(portfolio, tax, {'proposal': plan}, 'broker', '2026-10-05', 'a'*64)
    assert request['cash_usd'] == 2000
    assert portfolio.cash.amount == D(2200)
