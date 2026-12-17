"""Bridge contracts; financial arithmetic is tested once in Merrillfront."""
from dataclasses import replace
from datetime import date
from decimal import Decimal as D
from types import SimpleNamespace

import pytest

from src.planner import household_scoring as simulation
from src.planner.config import SymbolMapping
from src.planner.optimizer.composition import _digest
from src.planner.optimizer.trade_plan import SellAction, BuyAction, TradePlan
from src.planner.optimizer.types import BuyOrder
from src.planner.types import Cash, TaxLot
from src.planner.orders import finalize_buy_orders
from tests.planner.test_joint_tax_model import model
from tests.planner.test_optimizer import _config
from tests.planner.test_optimizer_stages import _lot, _portfolio


def fixture():
    lot = TaxLot('VTI', D(100), D(8000), date(2020, 1, 1), D(100), date(2020, 1, 1))
    portfolio = SimpleNamespace(lots=[lot], cash=Cash('USD', D(2000)))
    tax = replace(model(), ca_gain_per_lot={0: -3000})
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
    assert 'fee_breakdown' not in request['candidates'][0]


def test_wire_replays_native_booked_commissions_and_separate_spread():
    book = _portfolio([_lot('VTI', 100, 8000, 100), _lot('VTI', 100, 9000, 100)])
    config = _config(commission_per_share=D('.02'), min_commission=D('1.25'),
                     estimated_spread_pct=D('.000333'), buy_limit_buffer=D('.01'))
    mapping = SymbolMapping({'VTI': {'US': D(1)}, 'VGSH': {'Bonds': D(1)}}, {}, True)
    target = {'US': D('.6'), 'Bonds': D('.4')}
    plan = TradePlan(
        (SellAction('VTI', 'US', 1000, 100, 1, 'rebal_sell', 10),
         SellAction('VTI', 'US', 4000, 800, 0, 'rebal_sell', 40)),
        (), {'US': 15000}, 0, 0, 0, 0, 900, 0, 'optimal',
    )
    order = BuyOrder('VGSH', 'Bonds', 10, D(100), D(101), D(1010))
    plan = finalize_buy_orders(plan, book, [order], config, mapping, target)
    tax = SimpleNamespace(fx=1.3, ca_gain_per_lot=[2600, 1300])

    def request(candidate_plan, candidate_order=order):
        return simulation.make_request(book, tax, {'proposal': candidate_plan}, 'broker',
                                       '2026-10-05', 'a'*64, orders_by_plan={'proposal': [candidate_order]})

    candidate = request(plan)['candidates'][0]
    assert candidate['sales'] == [{'lot': 1, 'fraction': .1}, {'lot': 0, 'fraction': .4}]
    assert candidate['fee_breakdown'] == dict(
        sale_commissions_usd=[.25, 1.], buy_commissions_usd=[1.25], spread_allowance_usd=1.99,
    )
    assert candidate['fees_usd'] == 4.49

    with pytest.raises(ValueError, match='stale or invalid'):
        request(plan, replace(order, price=D(101)))

    receipt = {k: v for k, v in plan.verification_receipt.items() if k != 'receipt_sha256'}
    receipt['booking'] = {**receipt['booking'], 'commissions_usd': '9.00'}
    with pytest.raises(ValueError, match='do not reconcile'):
        request(replace(plan, verification_receipt={**receipt, 'receipt_sha256': _digest(receipt)}))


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
