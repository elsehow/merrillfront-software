from dataclasses import replace
from decimal import Decimal as D
from pathlib import Path

import cvxpy as cp
import pytest

from src.planner.optimizer.joint_tax import Hinges, JointTaxModel
from src.planner.tax import estimate_annual_tax
from src.planner.shared_basis import load_shared_basis
from src.planner.facts import FactsUnavailable, newest_export_pair
from src.planner.loader import load_portfolio
from tests.planner.test_tax import TestEstimateAnnualTax as ProfileFixture


def model():
    profile = replace(ProfileFixture()._profile(), niit_threshold=D(250000))
    return JointTaxModel(profile, -5000, 2000, 50000, 12000,
                         30000, 100000, 1.37, {}, {}, {}, -150000, 150000, 'test')


@pytest.mark.parametrize('st,lt,ca', [
    (0, 0, 0), (10000, -10000, 10000), (-10000, 10000, -10000),
    (-10000, -20000, -100000), (100000, 0, 1000000),
    (0, 500000, 1000000), (500000, -100000, 0), (-500000, 100000, 0),
    (2000, 1000, -5000),
])
def test_joint_ledger_and_reporting_adapters_agree(st, lt, ca):
    m = model()
    # Compare the optimizer's final assessment with the portfolio report.
    # The MILP's search graph is checked against its scalar form below.
    actual, _ = m.assess(st, lt, ca)
    expected = estimate_annual_tax(m.profile, D(st - 5000), D(lt + 2000), D(50000), D(0),
                    D(100000), D(30000 + ca), D('1.37'), qualified_dividends_amount=D(12000))
    assert actual['us_tax'] == pytest.approx(float(expected['us_tax']), abs=1e-6)
    # This household has no OAS recovery. The optimizer includes any
    # minimum tax, which the report lists separately from regular tax.
    assert expected['ca_before_credits'] == expected['ca_tax'] + expected['ca_minimum_tax']
    assert actual['ca_tax_cad'] == pytest.approx(float(expected['ca_before_credits']), abs=1e-6)
    assert actual['carryforward_st'] == pytest.approx(float(expected['loss_carryforward_st']))
    assert actual['carryforward_lt'] == pytest.approx(float(expected['loss_carryforward_lt']))


def test_milp_credit_hinges_cannot_invent_tax_offsets():
    m = model()
    st, lt, ca = cp.Variable(), cp.Variable(), cp.Variable()
    h = Hinges(1e7)
    a = m.accounts(st, lt, ca, h)
    problem = cp.Problem(cp.Minimize(a['us_tax'] + a['ca_tax_cad'] - .2 * a['carryforward_lt']),
                          h.constraints + [st == 20000, lt == -30000, ca == 450000])
    problem.solve(solver=cp.SCIP)
    expected = m.accounts(20000, -30000, 450000, Hinges())
    assert problem.status == 'optimal'
    for key in ('us_tax', 'ca_tax_cad', 'carryforward_st', 'carryforward_lt'):
        assert a[key].value == pytest.approx(expected[key], abs=.01)


def test_final_assessment_keeps_broker_interest_separate_from_dividends():
    from src.planner.merrillfront_tax import assess_year

    m = replace(model(), dividends=12000, ca_distributions_usd=15000,
                broker_interest_usd=D("2750.25"))
    graph_before = replace(m, dividends=14750.25, ca_distributions_usd=17750.25,
                           broker_interest_usd=D(0))
    request = m.year(0, 0, 0)
    owner = request["people"][0]
    assert ["OrdinaryInterest", D("2750.25")] in owner["us"]
    assert ["QualifiedDividendUS", D("12000")] in owner["us"]
    assert all(facet != "OrdinaryDividendUS" for facet, _ in owner["us"])
    assert ["OrdinaryInterest", D("2750.25") * D("1.37")] in owner["canada"]
    assert ["OrdinaryDividendUS", D("15000") * D("1.37")] in owner["canada"]
    assert m.inputs(0, 0, 0) == graph_before.inputs(0, 0, 0)

    annual, receipt = assess_year(request)
    actual, actual_receipt = m.assess(0, 0, 0)
    assert actual["household_tax"] == float(annual["tax"])
    assert actual_receipt == receipt
    with pytest.raises(ValueError, match="interest expense"):
        replace(m, broker_interest_usd=D("-1")).year(0, 0, 0)


def test_canadian_bank_does_not_erase_us_tax():
    m = replace(model(), starting_st=0, starting_lt=0, ca_bank=1e9)
    before = m.accounts(0, 0, 0, Hinges())
    after = m.accounts(0, 10000, 20000, Hinges())
    assert after['us_tax'] - before['us_tax'] == pytest.approx(1880)
    assert after['ca_tax_cad'] == before['ca_tax_cad']
    assert after['ca_bank'] == before['ca_bank'] - 10000


def test_shared_basis_is_fixed_when_market_quotes_change(live_bundle):
    facts = live_bundle.config.facts
    positions, realized = newest_export_pair(facts.exports_dir)
    book = load_portfolio(positions, realized)
    first = load_shared_basis(facts, positions, book.lots)
    marked = tuple(replace(lot, market_price=lot.market_price * 2) for lot in book.lots)
    second = load_shared_basis(facts, positions, marked)
    assert {s: p.total_cad_cost for s, p in first.pools.items()} == {s: p.total_cad_cost for s, p in second.pools.items()}
    assert first.provisional
    assert first.ytd_low < first.net_for_year(first.as_of.year) < first.ytd_high


def test_shared_basis_rejects_altered_or_reordered_export(live_bundle, tmp_path):
    facts = live_bundle.config.facts
    positions, realized = newest_export_pair(facts.exports_dir)
    book = load_portfolio(positions, realized)
    changed = tmp_path / positions.name
    changed.write_bytes(positions.read_bytes() + b'\n')
    with pytest.raises(FactsUnavailable, match='does not match'):
        load_shared_basis(facts, changed, book.lots)
    with pytest.raises(FactsUnavailable, match='identity'):
        load_shared_basis(facts, positions, tuple(reversed(book.lots)))


def test_scheduled_withdrawals_raise_the_cost_of_consuming_retained_losses():
    from src.planner.optimizer.types import _Rates
    from tests.planner.test_optimizer import _config
    config = replace(_config(), expected_holding_years=18, step_up_at_death=False)
    rates = _Rates(.32, .24, 0, 0, 37000, .24, 1e6)
    later = replace(model(), starting_st=-40000, starting_lt=0, ca_ytd=0, ca_bank=0)
    soon = replace(later, future_loss_uses=((100000, 0, 1),))
    assert soon.value(0, 10000, 0, rates, config, Hinges()) > later.value(0, 10000, 0, rates, config, Hinges())
