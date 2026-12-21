"""The courier for the rebalancing rule: what it sends, what it returns, how its settings are read.

All inputs are invented; the shares, prices and basis come from the composition demo.
"""
from dataclasses import replace
from datetime import date, timedelta
from decimal import Decimal as D

import pytest

from src.planner import rule
from tests.planner.composition_case import BOND, DAY
from src.planner.composition_workflow import readiness
from src.planner.types import RealizedTrade, TaxLot
from tests.planner.test_composition_workflow import case  # noqa: F401 (fixture)

OLD = date(2023, 1, 1)
BUYS = ('VT', BOND)


def lot(symbol='INVENTED_A', quantity=10, basis=50, price=10, opened=OLD, **kwargs):
    return TaxLot(symbol, D(quantity), D(basis), opened, D(price), opened, **kwargs)


class Sent(Exception):
    """The courier's request, stopped before the rule answers."""


def sent(case, monkeypatch, **changes):
    def courier(operation, request):
        raise Sent(request)

    monkeypatch.setattr(rule, 'invoke', courier)
    with pytest.raises(Sent) as stopped:
        rule.propose(replace(case, **changes), {s: D(10) for s in BUYS}, {})
    return stopped.value.args[0]


def test_the_request_states_every_lot_and_the_rule_chooses_which_it_may_sell(case, monkeypatch):
    # Which lots may be sold is the rule's choice in Rust (`proposal::tests`): the courier sends every lot
    # with what it read, the lots the caller blocked, the symbols that cannot be traded and the classes.
    lots = [lot(lot_id='a'), lot(lot_id='b', quantity='.5'), lot('INVENTED_B', price=0, lot_id='c'), lot(), lot()]
    request = sent(case, monkeypatch, portfolio=replace(case.portfolio, lots=tuple(lots)),
                   blocked_sales=frozenset({3, 0}))
    assert 'offered' not in request and request['blocked'] == [0, 3]
    assert [(row['lot_id'], row['quantity'], row['price_usd']) for row in request['lots']] == [
        ('a', '10', '10'), ('b', '0.5', '10'), ('c', '10', '0'), (None, '10', '10'), (None, '10', '10')]
    assert request['non_tradable'] == ['HOLX.CVR']
    assert request['composition']['instruments'] == {s: case.composition_policy.security_classes[s]
                                                     for s in ('INVENTED_A', 'INVENTED_B', *BUYS)}


def test_the_request_states_the_realized_trades_as_read(case, monkeypatch):
    # The rule takes the recent losses from them (`proposal::tests`).
    trades = (RealizedTrade('INVENTED_A', DAY - timedelta(days=3), D(2), D('-4.5'), D(25), OLD),
              RealizedTrade('VT', DAY - timedelta(days=9), D(1), D(3), D(7), OLD))
    request = sent(case, monkeypatch, portfolio=replace(case.portfolio, realized_trades=trades))
    assert 'recent_losses' not in request
    assert request['realized_trades'] == [
        dict(symbol='INVENTED_A', date='2026-10-25', result_usd='-4.5'),
        dict(symbol='VT', date='2026-10-19', result_usd='3')]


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
    # The rule totals the sales' gains and losses: the sixty shares at 10 cost 300.
    assert (plan.total_gains_realized, plan.total_losses_harvested) == (300.0, 0.0)
    # The basket is booked in the same call: the plan carries the verifier's receipt and the company review of it.
    assert plan.verification_receipt['status'] == 'limited' and not plan.verification_receipt['violations']
    assert plan.composition_review['result']['within_band']
    assert plan.rule['funds'] == ['VT', BOND]
    assert all(o.shares == int(o.shares) for o in orders)


def test_the_request_states_a_review_with_no_cash_needed_beyond_the_reserve(case, monkeypatch):
    sent, native = {}, rule.invoke

    def courier(operation, request):
        sent.update(request)
        return native(operation, request)

    monkeypatch.setattr(rule, 'invoke', courier)
    prices = {s: D(10) for s in BUYS}
    plan, _ = rule.propose(case, prices, {s: DAY.isoformat() for s in prices})
    assert sent['cash_needed_usd'] == '0' and sent['review'] is True
    # The cash is above the reserve and the section does not invest it: the cash step does nothing.
    measures = plan.rule['measures']
    assert {measures[k] for k in ('cash_to_stock_usd', 'cash_to_bond_usd', 'cash_raised_usd', 'cash_short_usd')} == {'0'}
    assert set(plan.rule['reasons'].values()) <= {'band', 'company_limit', 'excess'}


def test_propose_without_the_rule_or_with_wrong_fund_classes_is_refused(case):
    prices = {s: D(10) for s in BUYS}
    with pytest.raises(ValueError, match='State the rebalancing rule'):
        rule.propose(replace(case, config=replace(case.config, rebalancing_rule=None)), prices, {})
    wrong = dict(case.config.rebalancing_rule, bond_fund='VT')
    with pytest.raises(ValueError, match='classified as stock'):
        rule.propose(replace(case, config=replace(case.config, rebalancing_rule=wrong)), prices, {})


def test_the_section_is_the_natives_and_the_basket_names_its_digest(case):
    assert case.config.rebalancing_rule['min_order_usd'] == '5' and case.config.rebalancing_rule['bond_fund'] == BOND
    prices = {s: D(10) for s in case.composition_policy.security_classes}
    other = replace(case.config, rebalancing_rule_sha256='0' * 64)
    with pytest.raises(ValueError, match='different rebalancing rule section'):
        rule.propose(replace(case, config=other), {s: prices[s] for s in BUYS}, {})
