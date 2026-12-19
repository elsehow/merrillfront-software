"""Native company review and rounded verification of the rule's basket, with invented inputs."""
from dataclasses import replace
from datetime import date
from decimal import Decimal as D
import json

import pytest

from src.planner import rule
from tests.planner.composition_case import DAY
from src.planner.optimizer.composition import validate_review
from src.planner.optimizer.errors import PostconditionViolation
from src.planner.types import Cash
from tests.planner.test_composition_workflow import case  # noqa: F401 (fixture)


def basket(inputs, price=D(10)):
    """The rule's plan, booked and reviewed, and its orders."""
    prices = {symbol: price for symbol in inputs.composition_policy.security_classes}
    return rule.propose(inputs, prices, {symbol: DAY.isoformat() for symbol in prices})


def test_rule_basket_is_booked_and_reviewed_by_the_native_company_review(case):
    final, orders = basket(case)
    validate_review(final, case.portfolio, orders)
    report = final.composition_review['result']
    assert report['within_band']
    assert all(b.quantity is not None for b in final.buys)
    assert D(report['after']['cash']['actual_usd']) >= D(case.config.min_cash_reserve)
    assert final.verification_receipt['status'] == 'limited'
    assert final.verification_receipt['composition'] == report
    assert not final.verification_receipt['violations']
    assert report['recommendation_eligible'] is False
    assert final.transaction_cost == float(final.verification_receipt['booking']['transaction_cost'])


def test_changed_source_or_trades_cannot_keep_old_evidence(case):
    plan, orders = basket(case)
    with pytest.raises(ValueError, match='stale'):
        validate_review(replace(plan, buys=()), case.portfolio)
    with pytest.raises(ValueError, match='stale'):
        validate_review(plan, replace(case.portfolio, cash=Cash('USD', D(101))))


def test_frozen_other_account_changes_target_but_cannot_supply_cash(case):
    plan, _ = basket(case)
    policy = replace(case.composition_policy, additional_holdings=(
        dict(symbol='INVENTED_B', asset_class='Equity', value_usd='200'),))
    other, _ = basket(replace(case, composition_policy=policy))
    before = D(plan.composition_review['result']['before']['portfolio_usd'])
    assert D(other.composition_review['result']['before']['portfolio_usd']) == before + 200
    assert other.composition_review['result']['within_band']
    assert other.post_trade_allocation['Cash'] >= float(case.config.min_cash_reserve) - .01


def test_identifier_matches_reach_the_company_review(case):
    plan, _ = basket(case)
    assert set(plan.composition_review['result']['before']['companies']) == {
        'cusip-issuer:123456', 'cusip-issuer:654321'}


def test_stale_bundle_and_misclassification_are_rejected(case):
    policy = replace(case.composition_policy, today=date(2026, 11, 1))
    with pytest.raises(ValueError, match='date'):
        basket(replace(case, composition_policy=policy))
    policy = replace(case.composition_policy, security_classes={
        **case.composition_policy.security_classes, 'INVENTED_A': 'Bond'})
    with pytest.raises(ValueError, match='classifications differ'):
        basket(replace(case, composition_policy=policy))


def test_policy_must_match_the_evidence(case):
    from src.planner.optimizer.composition import policy_id
    plan, _ = basket(case)
    changed = replace(case.composition_policy, max_company_drift_weight='.06')
    with pytest.raises(ValueError, match='policy changed'):
        validate_review(plan, case.portfolio, policy=changed)
    assert policy_id(None) is None


def uncertain_inputs(inputs, tmp_path, budget=None):
    from tools.facts.compositions import Store
    source = dict(provider='vanguard', page='https://example.invalid/page',
                  url='https://example.invalid/file', min_published_weight=1, max_turnover=.9)
    symbols = ('VT', 'INVENTED_A', 'INVENTED_B')
    store = Store(tmp_path / 'uncertain', dict(schema_version=1, sources={s: source for s in symbols},
        policy=dict(max_checked_age_days=7, retry_after_days=1, max_holdings_age_days={'vanguard': 40})))
    for symbol, weights in [('VT', (50, 50, 0)), ('INVENTED_A', (99, 0, 1)), ('INVENTED_B', (0, 100, 0))]:
        rows = [dict(holdingName='Invented Cedar', ticker='CEDAR', cusip='123456101', country='US'),
                dict(holdingName='Invented Elm', ticker='ELM', cusip='654321101', country='US'),
                dict(holdingName='Unidentified invented stock', country='US')]
        raw = json.dumps({'latestEffectiveDate': DAY.isoformat(), DAY.isoformat(): {'equity': [
            dict(r, percentOfFunds=w) for r, w in zip(rows, weights) if w]}}).encode()
        store.ingest(symbol, raw, DAY)
    policy = replace(inputs.composition_policy, bundle=store.freeze(list(symbols), DAY),
                     max_unidentified_weight=budget)
    return replace(inputs, composition_policy=policy)


def test_uncertainty_is_explicit_and_budget_cannot_be_exceeded(case, tmp_path):
    uncertain = uncertain_inputs(case, tmp_path)
    with pytest.raises(ValueError, match='incomplete company coverage'):
        basket(uncertain)
    with pytest.raises(ValueError, match='exceeds explicit budget'):
        basket(replace(uncertain, composition_policy=replace(
            uncertain.composition_policy, max_unidentified_weight='.001')))


def test_bounded_unknowns_reach_whole_shares_and_native_review(case, tmp_path):
    uncertain = uncertain_inputs(case, tmp_path, '.05')
    final, orders = basket(uncertain)
    validate_review(final, uncertain.portfolio, orders, policy=uncertain.composition_policy)
    result = final.composition_review['result']
    bounds = result['uncertainty']
    assert result['within_band'] and not result['before']['complete_coverage']
    assert 0 < D(bounds['actual_after_usd']) <= D(bounds['maximum_usd'])
    warning = next(w for w in final.composition_review['warnings'] if w['code'] == 'uncertainty_budget')
    assert D(warning['evidence']['actual_after_usd']) == D(bounds['actual_after_usd'])
    assert any(w['code'] == 'error_bound_incomplete' for w in final.composition_review['warnings'])
    assert all(-D(result['band_usd']) <= D(lo) <= D(hi) <= D(result['band_usd'])
               for lo, hi in bounds['company_drift_intervals_usd'].values())
    assert final.verification_receipt['composition']['uncertainty'] == bounds


def test_company_band_survives_material_costs_and_share_rounding(case):
    data = replace(case, config=replace(case.config, min_commission=D(5), estimated_spread_pct=D('.002')))
    final, orders = basket(data)
    validate_review(final, data.portfolio, orders)
    assert final.transaction_cost >= 5
    assert final.composition_review['result']['within_band']
    assert D(final.composition_review['result']['after']['cash']['actual_usd']) >= D(data.config.min_cash_reserve)


def test_joint_us_canadian_tax_model_with_company_review(case):
    from tests.planner.test_joint_tax_model import model
    # A quarter of each lot's value, in CAD, is Canadian gain.
    gains = {i: float(lot.market_value) * 1.37 / 4 for i, lot in enumerate(case.portfolio.lots)}
    joint = replace(model(), ca_gain_per_lot=gains, ca_gain_low_per_lot=gains, ca_gain_high_per_lot=gains)
    data = replace(case, joint_tax=joint)
    final, orders = basket(data)
    validate_review(final, data.portfolio, orders)
    assert final.composition_review['result']['within_band']
    assert final.total_gains_realized > 0
    tax = final.verification_receipt['tax']
    reference = tax['reference']
    ca = D(reference['sale_gain_cad'])
    lt = D(tax['sale_gain_lt_usd'])
    st = D(tax['sale_gain_st_usd'])
    import json
    import subprocess
    from src.planner.merrillfront_tax import _wire, binary_path

    def us_tax(st, lt, ca):
        """The tax engine's own dry run of the year, read straight from its binary."""
        done = subprocess.run([binary_path()], text=True, capture_output=True, check=True, timeout=15,
                              input=json.dumps(_wire(joint.year(st, lt, ca)), sort_keys=True, allow_nan=False))
        return float(json.loads(done.stdout)['result']['us_before_credits'])

    assert float(reference['incremental_us_tax_before_credits_usd']) == pytest.approx(
        us_tax(st, lt, ca) - us_tax(0, 0, 0))
    assert len(reference['before']['us_losses']) == len(reference['after']['us_losses']) == 2


def test_structured_warnings_survive_finalization_and_do_not_waive_export_gates(case):
    from src.planner.plan_review import review_plan
    final, orders = basket(case)
    codes = {w['code'] for w in final.composition_review['warnings']}
    assert {'residual_drift', 'assessment_incomplete'} <= codes
    payload = review_plan(final, case.portfolio, orders)
    assert payload['export_blockers']  # composition success is not order authority
    assert any(w['code'] == 'existing_gate_blocked' and w['scope'] == 'order_export'
               for w in payload['structured_warnings'])
    assert payload['warning_assessment']['execution_authority'] is False
    validate_review(final, case.portfolio, orders)


def test_native_receipt_rejects_replaced_prices_and_portfolio(case):
    from src.planner.optimizer.verify import check_receipt_binding

    final, orders = basket(case)
    check_receipt_binding(final, case.portfolio, orders)
    changed = [replace(orders[0], price=orders[0].price + D(1)), *orders[1:]]
    with pytest.raises(ValueError, match='stale or invalid'):
        check_receipt_binding(final, case.portfolio, changed)
    changed_book = replace(case.portfolio, cash=Cash('USD', D(101)))
    with pytest.raises(ValueError, match='stale or invalid'):
        check_receipt_binding(final, changed_book, orders)
