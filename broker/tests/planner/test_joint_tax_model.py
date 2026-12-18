from dataclasses import replace
from decimal import Decimal as D
from pathlib import Path

import pytest

from src.planner.optimizer.joint_tax import JointTaxModel
from src.planner.shared_basis import load_shared_basis
from src.planner.facts import FactsUnavailable, newest_export_pair
from src.planner.loader import load_portfolio
from tests.planner.test_tax import profile


def model():
    return JointTaxModel(replace(profile(), niit_threshold=D(250000)), -5000, 2000, 50000, 12000,
                         30000, 100000, 1.37, {}, {}, {}, -150000, 150000, 'test')


def test_final_assessment_keeps_broker_interest_separate_from_dividends():
    from src.planner.merrillfront_tax import assess_year

    m = replace(model(), dividends=12000, ca_distributions_usd=15000,
                broker_interest_usd=D("2750.25"))
    request = m.year(0, 0, 0)
    owner = request["people"][0]
    assert ["OrdinaryInterest", D("2750.25")] in owner["us"]
    assert ["QualifiedDividendUS", D("12000")] in owner["us"]
    assert all(facet != "OrdinaryDividendUS" for facet, _ in owner["us"])
    assert ["OrdinaryInterest", D("2750.25") * D("1.37")] in owner["canada"]
    assert ["OrdinaryDividendUS", D("15000") * D("1.37")] in owner["canada"]

    annual, receipt = assess_year(request)
    actual, actual_receipt = m.assess(0, 0, 0)
    assert actual["household_tax"] == float(annual["tax"])
    assert actual_receipt == receipt
    with pytest.raises(ValueError, match="interest expense"):
        replace(m, broker_interest_usd=D("-1")).year(0, 0, 0)


def test_shared_basis_is_fixed_when_market_quotes_change(live_bundle):
    facts = live_bundle.config.facts
    positions, realized = newest_export_pair(facts.exports_dir)
    book = load_portfolio(positions, realized)
    first = load_shared_basis(facts, positions, book.lots)
    marked = tuple(replace(lot, market_price=lot.market_price * 2) for lot in book.lots)
    second = load_shared_basis(facts, positions, marked)
    assert first.lot_costs == second.lot_costs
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
