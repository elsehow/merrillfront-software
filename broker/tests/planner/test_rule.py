"""The courier for the rebalancing rule: which lots it offers, what it returns, how its settings are read.

All inputs are invented; the shares, prices and basis come from the composition demo.
"""
from dataclasses import replace
from datetime import date, timedelta
from decimal import Decimal as D

import pytest

from src.planner import rule
from src.planner.composition_demo import BOND, DAY
from src.planner.composition_workflow import readiness
from src.planner.config import RebalanceRule
from src.planner.orders import finalize_buy_orders
from src.planner.types import TaxLot
from tests.planner.test_composition_workflow import case  # noqa: F401 (fixture)

OLD = date(2023, 1, 1)
BUYS = ('VT', BOND)


def lot(symbol='INVENTED_A', quantity=10, basis=50, price=10, opened=OLD, **kwargs):
    return TaxLot(symbol, D(quantity), D(basis), opened, D(price), opened, **kwargs)


def offered(case, lots, buys=BUYS, classes=None, **changes):
    policy = replace(case.composition_policy, security_classes={**case.composition_policy.security_classes, **(classes or {})})
    inputs = replace(case, portfolio=replace(case.portfolio, lots=tuple(lots)), composition_policy=policy, **changes)
    return [row['lot'] for row in rule.sellable_lots(inputs, buys)]


def test_positions_that_cannot_be_traded_are_not_offered(case):
    lots = [lot(), lot('HOLX.CVR'), lot('UNCLASSIFIED'), lot(quantity='.5'), lot('INVENTED_B', price=0)]
    assert offered(case, lots, classes={'HOLX.CVR': 'Equity'}) == [0]


def test_a_lot_the_caller_blocked_is_not_offered(case):
    lots = [lot(lot_id='a'), lot(lot_id='b')]
    assert offered(case, lots, blocked_sales=frozenset({1})) == [0]


def test_a_loss_lot_after_a_recent_purchase_of_its_symbol_waits(case):
    recent = DAY - timedelta(days=5)
    lots = [lot(basis=200, lot_id='loss'), lot(basis=50, opened=recent, lot_id='new'),
            lot('INVENTED_B', basis=200, lot_id='other loss'), lot('INVENTED_B', basis=50, lot_id='other gain')]
    # INVENTED_A and INVENTED_B are equivalents, so a recent purchase of either holds back a loss lot of both.
    assert offered(case, lots) == [1, 3]
    # A gain is never held back; a loss lot with no recent purchase is offered.
    assert offered(case, lots[:1]) == [0]


def test_a_loss_lot_of_a_symbol_about_to_be_bought_or_its_equivalent_waits(case):
    lots = [lot('VT', basis=200, lot_id='a'), lot('VT', basis=50, lot_id='b'),
            lot('INVENTED_A', basis=200, lot_id='c'), lot('INVENTED_A', basis=50, lot_id='d')]
    assert offered(case, lots) == [1, 2, 3]
    assert offered(case, lots, buys=('INVENTED_B', BOND)) == [0, 1, 3]


def test_identical_twins_without_a_broker_lot_reference_are_not_offered(case):
    twins = [lot(), lot()]
    assert offered(case, twins) == []
    assert offered(case, twins + [lot(basis=40)]) == [2]
    assert offered(case, [lot(lot_id='a'), lot(lot_id='b')]) == [0, 1]
    # Lots split from one order share a broker reference and cannot be told apart by it.
    assert offered(case, [lot(lot_id='a', originating_reference=True)] * 2) == []


def test_rows_carry_what_the_rule_needs(case):
    [row] = rule.sellable_lots(replace(case, portfolio=replace(case.portfolio, lots=(lot(lot_id='a'),))), BUYS)
    assert row == dict(lot=0, symbol='INVENTED_A', quantity=D(10), price_usd=D(10), basis_usd=D(50),
                       holding_started='2023-01-01', bond=False)


def test_propose_buys_only_the_two_funds_in_whole_shares_and_reaches_the_final_review(case):
    prices = {s: D(10) for s in case.composition_policy.security_classes}
    dates = {s: DAY.isoformat() for s in prices}
    assert readiness(case)['optimizer_inputs_ready']
    plan, orders = rule.propose(case, {s: prices[s] for s in BUYS}, dates)
    assert plan.solver_status == 'rule' and plan.rule['outside_company_limit'] == []
    # Cedar is 360.50 above its target of 544.50 and the limit is 60.50: sixty shares of INVENTED_A,
    # all Cedar, exchanged for the half-Cedar benchmark fund remove the 300 between them.
    assert [(s.symbol, s.lot_idx, s.quantity) for s in plan.sells] == [('INVENTED_A', 0, 60)]
    assert [(o.symbol, o.shares) for o in orders] == [('VT', 59)]
    # The buy's value is the booked whole-cent amount at the mark.
    assert [b.dollars for b in plan.buys] == [590.0]
    finalized = finalize_buy_orders(plan, case.portfolio, orders, case.config, case.mapping,
                                    frozen_marks={o.symbol: o.price for o in orders})
    assert finalized.composition_review['result']['within_band']
    assert all(o.shares == int(o.shares) for o in orders)


def test_propose_without_the_rule_or_with_wrong_fund_classes_is_refused(case):
    prices = {s: D(10) for s in BUYS}
    with pytest.raises(ValueError, match='State the rebalancing rule'):
        rule.propose(replace(case, config=replace(case.config, rule=None)), prices, {})
    wrong = replace(case.config.rule, bond_fund='VT')
    with pytest.raises(ValueError, match='classified as stock'):
        rule.propose(replace(case, config=replace(case.config, rule=wrong)), prices, {})


SETTINGS = dict(lower_trigger='.75', lower_destination='.78', upper_destination='.82', upper_trigger='.85',
                max_gain_per_excess='.05', min_excess_share='.5', trading_cost='.002', min_order_usd=100, bond_fund='BND')


def test_settings_are_read_exactly_as_stated():
    settings = RebalanceRule.read(SETTINGS)
    assert settings.lower_trigger == D('.75') and settings.min_order_usd == D(100) and settings.bond_fund == 'BND'
    assert RebalanceRule.read(None) is None


def test_settings_have_no_defaults_and_no_extras():
    with pytest.raises(ValueError, match='must state exactly'):
        RebalanceRule.read({k: v for k, v in SETTINGS.items() if k != 'trading_cost'})
    with pytest.raises(ValueError, match='must state exactly'):
        RebalanceRule.read({**SETTINGS, 'tolerance': '.1'})
    with pytest.raises(ValueError, match='must state exactly'):
        RebalanceRule.read(['bond_fund'])
