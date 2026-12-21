"""The courier for the rebalancing rule: which lots it offers, what it returns, how its settings are read.

All inputs are invented; the shares, prices and basis come from the composition demo.
"""
from dataclasses import replace
from datetime import date, timedelta
from decimal import Decimal as D

import pytest

from src.planner import rule
from tests.planner.composition_case import BOND, DAY
from src.planner.composition_workflow import readiness
from src.planner.types import TaxLot
from tests.planner.test_composition_workflow import case  # noqa: F401 (fixture)

OLD = date(2023, 1, 1)
BUYS = ('VT', BOND)


def lot(symbol='INVENTED_A', quantity=10, basis=50, price=10, opened=OLD, **kwargs):
    return TaxLot(symbol, D(quantity), D(basis), opened, D(price), opened, **kwargs)


def offered(case, lots, classes=None, **changes):
    policy = replace(case.composition_policy, security_classes={**case.composition_policy.security_classes, **(classes or {})})
    inputs = replace(case, portfolio=replace(case.portfolio, lots=tuple(lots)), composition_policy=policy, **changes)
    return [row['lot'] for row in rule.sellable_lots(inputs)]


def test_positions_that_cannot_be_traded_are_not_offered(case):
    lots = [lot(), lot('HOLX.CVR'), lot('UNCLASSIFIED'), lot(quantity='.5'), lot('INVENTED_B', price=0)]
    assert offered(case, lots, classes={'HOLX.CVR': 'Equity'}) == [0]


def test_a_lot_the_caller_blocked_is_not_offered(case):
    lots = [lot(lot_id='a'), lot(lot_id='b')]
    assert offered(case, lots, blocked_sales=frozenset({1})) == [0]


def test_loss_lots_are_offered_and_the_rule_holds_back_those_the_replacement_rules_bar(case):
    # A recent purchase of the symbol or an equivalent, or a fund about to be bought, would hold a loss lot
    # back; the rule decides that in Rust (`proposal::tests`), so the courier offers every sellable lot.
    recent = DAY - timedelta(days=5)
    lots = [lot(basis=200, lot_id='loss'), lot(basis=50, opened=recent, lot_id='new'),
            lot('VT', basis=200, lot_id='fund loss'), lot('INVENTED_B', basis=50, lot_id='gain')]
    assert offered(case, lots) == [0, 1, 2, 3]


def test_identical_twins_without_a_broker_lot_reference_are_not_offered(case):
    twins = [lot(), lot()]
    assert offered(case, twins) == []
    assert offered(case, twins + [lot(basis=40)]) == [2]
    assert offered(case, [lot(lot_id='a'), lot(lot_id='b')]) == [0, 1]
    # Lots split from one order share a broker reference and cannot be told apart by it.
    assert offered(case, [lot(lot_id='a', originating_reference=True)] * 2) == []


def test_rows_name_the_lot_and_whether_it_is_a_bond(case):
    [row] = rule.sellable_lots(replace(case, portfolio=replace(case.portfolio, lots=(lot(lot_id='a'),))))
    assert row == dict(lot=0, bond=False)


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
