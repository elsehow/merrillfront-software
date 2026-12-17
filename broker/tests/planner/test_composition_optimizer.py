"""Native proposal and rounded composition verification with invented inputs."""
from dataclasses import asdict, replace
from datetime import date
from decimal import Decimal as D
import json
import os
from pathlib import Path

import pytest

from src.planner.config import Config, Equivalents, SymbolMapping, TaxRates
from src.planner.merrillfront_trades import module
from src.planner.optimizer import OptimizerInputs, compute_optimal_actions
from src.planner.optimizer.composition import CompositionPolicy, validate_review
from src.planner.optimizer.errors import PostconditionViolation
from src.planner.optimizer.types import BuyOrder
from src.planner.types import Cash, Portfolio, TaxLot
from src.planner.orders import compute_buy_orders, finalize_buy_orders

DAY = date(2026, 10, 5)


@pytest.fixture
def inputs(tmp_path, monkeypatch):
    from src.planner import clock
    monkeypatch.setenv('MERRILLFRONT_MODE', 'demo')
    monkeypatch.setattr(clock, 'today', lambda: DAY)
    module('composition')  # Select the installed reviewed shared implementation.
    from tools.facts.compositions import Store
    binary = Path(os.environ['MERRILLFRONT_BIN_DIR']) / 'finplan'
    source = dict(provider='vanguard', page='https://example.invalid/page',
                  url='https://example.invalid/file', min_published_weight=1, max_turnover=.9)
    store = Store(tmp_path / 'store', dict(schema_version=1,
        sources={s: source for s in ('VT', 'INVENTED_A', 'INVENTED_B')},
        policy=dict(max_checked_age_days=7, retry_after_days=1, max_holdings_age_days={'vanguard': 40})))
    rows = [dict(holdingName='Invented Cedar', ticker='CEDAR', cusip='123456101', country='US'),
            dict(holdingName='Invented Elm', ticker='ELM', cusip='654321101', country='US')]
    for symbol, weights in [('VT', (50, 50)), ('INVENTED_A', (100, 0)), ('INVENTED_B', (0, 100))]:
        raw = json.dumps({'latestEffectiveDate': DAY.isoformat(), DAY.isoformat(): {'equity': [
            dict(r, percentOfFunds=w) for r, w in zip(rows, weights) if w]}}).encode()
        store.ingest(symbol, raw, DAY)
    bundle = store.freeze(['VT', 'INVENTED_A', 'INVENTED_B'], DAY)
    lots = tuple(TaxLot(symbol, D(qty), D(basis), date(2023, 1, 1), D(10), date(2023, 1, 1))
                 for symbol, qty, basis in [('INVENTED_A', 80, 400), ('INVENTED_B', 20, 100)])
    portfolio = Portfolio(lots, Cash('USD', D(100)), (), (), DAY)
    mapping = SymbolMapping(_mappings={s: {'US': D(1)} for s in ('INVENTED_A', 'INVENTED_B', 'VT')},
                            _default={'US': D(1)}, _strict=True)
    config = Config(allocations={'target': {'US': D('.9')}}, default_allocation='target',
        eligible_funds=['INVENTED_A', 'INVENTED_B'], tolerance=D('.01'), expense_ratios={},
        tax_rates=TaxRates(short_term=D('.32'), long_term=D('.24')), max_data_staleness_days=2,
        wash_sale_window_days=31, buy_limit_buffer=D('0'), commission_per_share=D('.0035'),
        min_commission=D('.35'), estimated_spread_pct=D('0'), min_cash_reserve=D(100),
        loss_carryforward_st=D(0), loss_carryforward_lt=D(0), future_cash_needs=(), expected_cash_inflows=())
    policy = CompositionPolicy(bundle=bundle, direct_rows=[],
        allocation=dict(equity='.9', bond='0', reit='0', cash='.1'),
        security_classes={s: 'Equity' for s in ('INVENTED_A', 'INVENTED_B', 'VT')},
        binary=binary, today=DAY, max_company_drift_weight='.05', target_basis='published_stock_only_v1', identity_basis='identifiers_only_v1')
    return OptimizerInputs(portfolio, mapping, Equivalents(_pairs={'INVENTED_A': 'INVENTED_B',
        'INVENTED_B': 'INVENTED_A'}), config, {'US': D('.9')}, drift_band=.2,
        composition_policy=policy)


def orders(plan, price=D(10)):
    return [BuyOrder(b.symbol, b.asset_class, int(D(str(b.dollars)) / price + D('.000001')),
                     price, price, D(int(D(str(b.dollars)) / price + D('.000001'))) * price,
                     DAY.isoformat()) for b in plan.buys]


def test_existing_lot_engine_rebalances_inside_already_balanced_asset_class(inputs):
    baseline = compute_optimal_actions(replace(inputs, composition_policy=None))
    assert not baseline.sells
    plan = compute_optimal_actions(inputs)
    assert plan.solver_status == 'optimal'
    assert all(s.quantity == int(s.quantity) for s in plan.sells)
    assert plan.total_gains_realized == pytest.approx(sum(s.quantity * 5 for s in plan.sells))
    buys = compute_buy_orders(plan, inputs.portfolio, inputs.config)
    finalized = finalize_buy_orders(plan, inputs.portfolio, buys, inputs.config,
                                   inputs.mapping, inputs.target_allocation)
    validate_review(finalized, inputs.portfolio, buys)
    report = finalized.composition_review['result']
    assert report['within_band']
    assert D(report['after']['cash']['actual_usd']) >= 100
    assert finalized.verification_receipt['status'] == 'limited'
    assert finalized.verification_receipt['composition'] == report
    assert not finalized.verification_receipt['violations']
    assert report['recommendation_eligible'] is False
    assert not finalized.household_recommendation_id


def test_tax_aware_mode_uses_same_company_constraints(inputs):
    plan = compute_optimal_actions(replace(inputs, simplification_value=0))
    assert plan.composition_review['result']['within_band']
    assert plan.total_gains_realized > 0
    assert plan.post_trade_allocation['Cash'] >= 99.99


def test_existing_whole_share_fitter_preserves_company_band(inputs):
    policy = replace(inputs.composition_policy, max_company_drift_weight='.03')
    plan = compute_optimal_actions(replace(inputs, composition_policy=policy))
    # All buy prices already exist in the invented portfolio; no fetch occurs.
    buys = compute_buy_orders(plan, inputs.portfolio, inputs.config)
    finalized = finalize_buy_orders(plan, inputs.portfolio, buys, inputs.config,
                                   inputs.mapping, inputs.target_allocation)
    assert finalized.composition_review['result']['within_band']
    assert all(b.quantity is not None for b in finalized.buys)
    validate_review(finalized, inputs.portfolio, buys)


def test_rounding_and_changed_source_or_trades_cannot_keep_old_evidence(inputs):
    plan = compute_optimal_actions(inputs)
    with pytest.raises(PostconditionViolation) as error:
        finalize_buy_orders(plan, inputs.portfolio, orders(plan, D(175)), inputs.config,
                            inputs.mapping, inputs.target_allocation)
    assert any(v.kind == 'company_band' for v in error.value.violations)
    with pytest.raises(ValueError, match='stale'):
        validate_review(replace(plan, buys=()), inputs.portfolio)
    with pytest.raises(ValueError, match='stale'):
        validate_review(plan, replace(inputs.portfolio, cash=Cash('USD', D(101))))


def test_unresolved_other_account_and_incomplete_candidate_block(inputs):
    policy = replace(inputs.composition_policy, additional_holdings=(
        dict(symbol='UNKNOWN', asset_class='Equity', value_usd='100'),))
    with pytest.raises(ValueError, match='incomplete company coverage'):
        compute_optimal_actions(replace(inputs, composition_policy=policy))
    policy = replace(inputs.composition_policy, identity_basis='provider_and_estimated_v1')
    with pytest.raises(ValueError, match='verified identity'):
        compute_optimal_actions(replace(inputs, composition_policy=policy))


def test_frozen_other_account_changes_target_but_cannot_supply_cash(inputs):
    policy = replace(inputs.composition_policy, additional_holdings=(
        dict(symbol='INVENTED_B', asset_class='Equity', value_usd='200'),))
    plan = compute_optimal_actions(replace(inputs, composition_policy=policy))
    assert D(plan.composition_review['result']['before']['portfolio_usd']) == 1300
    assert plan.composition_review['result']['within_band']
    assert plan.post_trade_allocation['Cash'] >= 99.99


def test_infeasible_mandate_does_not_return_an_empty_success(inputs):
    policy = replace(inputs.composition_policy, max_company_drift_weight='0')
    with pytest.raises(ValueError, match='checked proposal within budget'):
        compute_optimal_actions(replace(inputs, composition_policy=policy,
            config=replace(inputs.config, eligible_funds=['INVENTED_A'])))


def test_security_master_issuer_evidence_reaches_existing_optimizer(inputs):
    from tools.demo.security_identity import reference
    from tools.facts.security_master import create, revise
    authorities, records, _ = reference()
    registry = revise(create(authorities), **records)
    policy = replace(inputs.composition_policy, identity_basis='security_master_v1', security_master=registry)
    plan = compute_optimal_actions(replace(inputs, composition_policy=policy))
    assert set(plan.composition_review['result']['before']['companies']) == {'company:cedar', 'company:elm'}
    assert plan.composition_review['packet']['inputs']['security_master'] == registry


def test_stale_bundle_and_misclassification_are_rejected(inputs):
    policy = replace(inputs.composition_policy, today=date(2026, 11, 1))
    with pytest.raises(ValueError, match='date'):
        compute_optimal_actions(replace(inputs, composition_policy=policy))
    policy = replace(inputs.composition_policy, security_classes={'INVENTED_A': 'Bond', 'INVENTED_B': 'Equity'})
    with pytest.raises(ValueError, match='classifications differ'):
        compute_optimal_actions(replace(inputs, composition_policy=policy))


def test_configured_policy_reaches_normal_transition_and_invalidates_evidence(inputs, tmp_path):
    from src.planner.optimizer.composition import configured_policy, policy_id
    from src.planner.transition import compute_transition_plan
    path = tmp_path / 'policy.json'
    raw = {k: v for k, v in asdict(inputs.composition_policy).items() if k not in ('today', 'binary')}
    path.write_text(json.dumps(raw))
    config = replace(inputs.config, composition_policy_path=path)
    policy = configured_policy(config)
    assert policy_id(policy) == policy_id(inputs.composition_policy)
    plan = compute_transition_plan(replace(inputs, config=config, composition_policy=None))
    assert plan.composition_review['result']['within_band']
    raw['max_company_drift_weight'] = '.06'
    path.write_text(json.dumps(raw))
    with pytest.raises(ValueError, match='policy changed'):
        validate_review(plan, inputs.portfolio, policy=configured_policy(config))
    raw['binary'] = '/unexpected/program'
    path.write_text(json.dumps(raw))
    with pytest.raises(ValueError, match='cannot set binary'):
        configured_policy(config)


def uncertain_inputs(inputs, tmp_path, budget=None):
    from tools.facts.compositions import Store
    source = dict(provider='vanguard', page='https://example.invalid/page',
                  url='https://example.invalid/file', min_published_weight=1, max_turnover=.9)
    store = Store(tmp_path / 'uncertain', dict(schema_version=1,
        sources={s: source for s in ('VT', 'INVENTED_A', 'INVENTED_B')},
        policy=dict(max_checked_age_days=7, retry_after_days=1, max_holdings_age_days={'vanguard': 40})))
    for symbol, weights in [('VT', (50, 50, 0)), ('INVENTED_A', (99, 0, 1)), ('INVENTED_B', (0, 100, 0))]:
        rows = [dict(holdingName='Invented Cedar', ticker='CEDAR', cusip='123456101', country='US'),
                dict(holdingName='Invented Elm', ticker='ELM', cusip='654321101', country='US'),
                dict(holdingName='Unidentified invented stock', country='US')]
        raw = json.dumps({'latestEffectiveDate': DAY.isoformat(), DAY.isoformat(): {'equity': [
            dict(r, percentOfFunds=w) for r, w in zip(rows, weights) if w]}}).encode()
        store.ingest(symbol, raw, DAY)
    policy = replace(inputs.composition_policy, bundle=store.freeze(['VT', 'INVENTED_A', 'INVENTED_B'], DAY),
                     max_unidentified_weight=budget)
    return replace(inputs, composition_policy=policy)


def test_uncertainty_is_explicit_and_budget_cannot_be_exceeded(inputs, tmp_path):
    uncertain = uncertain_inputs(inputs, tmp_path)
    with pytest.raises(ValueError, match='incomplete company coverage'):
        compute_optimal_actions(uncertain)
    with pytest.raises(ValueError, match='exceeds explicit budget'):
        compute_optimal_actions(replace(uncertain, composition_policy=replace(
            uncertain.composition_policy, max_unidentified_weight='.001')))


def test_bounded_unknowns_reach_solver_whole_shares_and_native_review(inputs, tmp_path):
    uncertain = uncertain_inputs(inputs, tmp_path, '.01')
    plan = compute_optimal_actions(uncertain)
    buys = compute_buy_orders(plan, uncertain.portfolio, uncertain.config)
    finalized = finalize_buy_orders(plan, uncertain.portfolio, buys, uncertain.config,
                                   uncertain.mapping, uncertain.target_allocation)
    validate_review(finalized, uncertain.portfolio, buys, policy=uncertain.composition_policy)
    result = finalized.composition_review['result']
    bounds = result['uncertainty']
    assert result['within_band'] and not result['before']['complete_coverage']
    assert D(bounds['actual_before_usd']) == 8
    assert 0 < D(bounds['actual_after_usd']) <= D(bounds['maximum_usd']) == 11
    assert bounds['strict_improvement_certified']
    warning = next(w for w in finalized.composition_review['warnings'] if w['code']=='uncertainty_budget')
    assert D(warning['evidence']['actual_after_usd']) == D(bounds['actual_after_usd'])
    assert any(w['code']=='error_bound_incomplete' for w in finalized.composition_review['warnings'])
    assert all(-D(result['band_usd']) <= D(lo) <= D(hi) <= D(result['band_usd'])
               for lo, hi in bounds['company_drift_intervals_usd'].values())
    assert finalized.verification_receipt['composition']['uncertainty'] == bounds


@pytest.mark.parametrize('case', ['basis', 'character', 'loss'])
def test_tax_lot_preference_with_company_band_and_final_share_fit(inputs, case):
    # Equal exposure and price isolate the tax reason for choosing one lot.
    old, recent = date(2023, 1, 1), date(2026, 9, 1)
    basis0, basis1 = (40, 400) if case == 'basis' else (200, 200)
    if case == 'loss':
        basis0, basis1 = 200, 600
    dates = (recent, old) if case == 'character' else (old, old)
    lots = tuple(TaxLot('INVENTED_A', D(40), D(basis), when, D(10), when)
                 for basis, when in zip((basis0, basis1), dates)) + (
        TaxLot('INVENTED_B', D(20), D(200), old, D(10), old),)
    data = replace(inputs, portfolio=replace(inputs.portfolio, lots=lots),
                   simplification_value=0)
    plan = compute_optimal_actions(data)
    a_sales = [s for s in plan.sells if s.symbol == 'INVENTED_A']
    assert a_sales and all(s.lot_idx == 1 for s in a_sales)
    if case == 'basis':
        assert plan.total_gains_realized == pytest.approx(0)
    elif case == 'loss':
        assert plan.total_losses_harvested > 0
    else:
        assert plan.total_gains_realized > 0
    buys = compute_buy_orders(plan, data.portfolio, data.config)
    final = finalize_buy_orders(plan, data.portfolio, buys, data.config,
                                data.mapping, data.target_allocation)
    validate_review(final, data.portfolio, buys)
    assert final.composition_review['result']['within_band']
    assert final.post_trade_allocation['Cash'] >= 99.99


def test_company_mandate_cannot_override_recent_loss_sale_buy_block(inputs):
    from datetime import timedelta
    from src.planner.types import RealizedTrade
    loss = RealizedTrade('INVENTED_B', DAY - timedelta(days=10), D(10),
                         D(-50), D(150), date(2023, 1, 1))
    data = replace(inputs, simplification_value=0,
        portfolio=replace(inputs.portfolio, realized_trades=(loss,)))
    # Elm exposure must rise, but its only available purchase is wash-blocked.
    with pytest.raises(ValueError, match='checked proposal within budget'):
        compute_optimal_actions(data)


def test_company_band_survives_material_costs_and_share_rounding(inputs):
    data = replace(inputs, simplification_value=0,
        config=replace(inputs.config, min_commission=D(5), estimated_spread_pct=D('.002')))
    plan = compute_optimal_actions(data)
    buys = compute_buy_orders(plan, data.portfolio, data.config)
    final = finalize_buy_orders(plan, data.portfolio, buys, data.config,
                                data.mapping, data.target_allocation)
    validate_review(final, data.portfolio, buys)
    assert final.transaction_cost >= 10
    assert final.composition_review['result']['within_band']
    assert D(final.composition_review['result']['after']['cash']['actual_usd']) >= 100


def test_joint_us_canadian_tax_model_with_company_constraints(inputs):
    from tests.planner.test_joint_tax_model import model
    gains = {0: 500.0, 1: 120.0}
    joint = replace(model(), ca_gain_per_lot=gains,
                    ca_gain_low_per_lot=gains, ca_gain_high_per_lot=gains)
    data = replace(inputs, simplification_value=0, joint_tax=joint)
    plan = compute_optimal_actions(data)
    buys = compute_buy_orders(plan, data.portfolio, data.config)
    final = finalize_buy_orders(plan, data.portfolio, buys, data.config,
                                data.mapping, data.target_allocation)
    validate_review(final, data.portfolio, buys)
    assert final.composition_review['result']['within_band']
    assert final.total_gains_realized > 0
    tax = final.verification_receipt['tax']
    reference = tax['reference']
    ca = D(reference['sale_gain_cad'])
    lt = D(tax['sale_gain_lt_usd'])
    st = D(tax['sale_gain_st_usd'])
    before, _ = joint.assess(0, 0, 0)
    after, _ = joint.assess(st, lt, ca)
    assert float(reference['incremental_us_tax_before_credits_usd']) == pytest.approx(
        after['us_tax'] - before['us_tax'])
    # The Canadian bank absorbs the gain. The new sale is treaty
    # re-sourced while the opening stock loss remains ordinary passive.
    # An annual-only trial loses that distinction.
    assert reference['sourcing'] == {
        'canadian_gain_usd': '0.00', 'treaty_gain_usd': str(lt),
        'foreign_loss_usd': '3000.00', 'domestic_loss_usd': '0.00',
        'estimated_payments': 1,
    }
    assert lt == D('129.65')
    assert D(reference['after']['us_credit']) - D(reference['before']['us_credit']) == D('12.20')
    assert D(reference['incremental_household_tax_usd']) == D('21.45')
    assert after['household_tax'] - before['household_tax'] == pytest.approx(-0.63)
    assert lt < D(str(final.total_gains_realized))
    assert len(reference['before']['us_losses']) == len(reference['after']['us_losses']) == 2


def test_structured_warnings_survive_finalization_and_do_not_waive_export_gates(inputs):
    from src.planner.plan_review import review_plan
    plan = compute_optimal_actions(inputs)
    buys = compute_buy_orders(plan, inputs.portfolio, inputs.config)
    final = finalize_buy_orders(plan, inputs.portfolio, buys, inputs.config,
                                inputs.mapping, inputs.target_allocation)
    codes = {w['code'] for w in final.composition_review['warnings']}
    assert {'issuer_relationship_unverified',
            'residual_drift', 'assessment_incomplete'} <= codes
    payload = review_plan(final, inputs.portfolio, buys)
    assert payload['export_blockers']  # composition success is not order authority
    assert any(w['code'] == 'existing_gate_blocked' and w['scope'] == 'order_export'
               for w in payload['structured_warnings'])
    assert payload['warning_assessment']['execution_authority'] is False
    validate_review(final, inputs.portfolio, buys)


def test_cash_only_company_review_preserves_cash_and_receipt(inputs):
    portfolio = replace(inputs.portfolio, lots=())
    policy = replace(inputs.composition_policy, allocation=dict(equity='0', bond='0', reit='0', cash='1'))
    config = replace(inputs.config, eligible_funds=[])
    data = replace(inputs, portfolio=portfolio, config=config, target_allocation={'US': D(0)},
                   composition_policy=policy)
    plan = compute_optimal_actions(data)
    final = finalize_buy_orders(plan, portfolio, [], data.config, data.mapping, data.target_allocation)
    receipt = final.verification_receipt
    assert receipt['status'] == 'limited'
    assert not receipt['sells'] and not receipt['purchases']
    assert D(receipt['booking']['closing_usd_at_limits']) == D(100)
    assert receipt['composition']['within_band']
    assert receipt['tax'] is None
    assert any('beneficial ownership' in finding for finding in receipt['unsupported'])


def test_native_receipt_rejects_replaced_prices_and_portfolio(inputs):
    from src.planner.optimizer.verify import check_receipt_binding

    plan = compute_optimal_actions(inputs)
    buys = compute_buy_orders(plan, inputs.portfolio, inputs.config)
    final = finalize_buy_orders(plan, inputs.portfolio, buys, inputs.config,
                                inputs.mapping, inputs.target_allocation)
    check_receipt_binding(final, inputs.portfolio, buys)
    changed = [replace(buys[0], price=buys[0].price + D(1)), *buys[1:]]
    with pytest.raises(ValueError, match='stale or invalid'):
        check_receipt_binding(final, inputs.portfolio, changed)
    changed_book = replace(inputs.portfolio, cash=Cash('USD', D(101)))
    with pytest.raises(ValueError, match='stale or invalid'):
        check_receipt_binding(final, changed_book, buys)


def test_frozen_fund_without_a_swap_partner_can_be_trimmed(inputs):
    # The fund register establishes the security type. No substitute purchase
    # is inferred when there is no named replacement.
    from src.planner.optimizer.stages import classify, composition_funds
    data = replace(inputs, equivalents=Equivalents(_pairs={}),
                   config=replace(inputs.config, eligible_funds=['INVENTED_B']))
    book = classify(data.portfolio, data.mapping, data.equivalents, composition_funds(data))
    assert {lot.symbol for lot in book.etf_all_lots} == {'INVENTED_A', 'INVENTED_B'}
    assert all(lot.swap_target is None for lot in book.etf_all_lots)
    plan = compute_optimal_actions(data)
    assert len(plan.sells) == 1
    assert plan.sells[0].action == 'rebal_sell'
    assert 0 < plan.sells[0].quantity < data.portfolio.lots[0].quantity
    assert {buy.symbol for buy in plan.buys} == {'INVENTED_B'}


def test_archived_turnover_request_is_never_reinterpreted_as_economic():
    from src.planner.optimizer.native import invoke
    with pytest.raises(ValueError, match='unknown field .*minimum_turnover'):
        invoke('search', {'minimum_turnover': True})
