"""Convenience may choose holdings, not change the allocation or cash policy."""
from dataclasses import replace
from decimal import Decimal as D

import pytest

from src.planner.config import SymbolMapping
from src.planner.constants import CASH_DRAG_RATE
from src.planner.optimizer import ProblemData, build_and_solve
from src.planner.optimizer.trade_plan import BuyAction, TradePlan
from src.planner.optimizer.validate import validate_plan
from src.planner.transition import compute_transition_plan
from src.planner.orders import compute_buy_orders, finalize_buy_orders
from tests.planner.test_optimizer import _config, _stk_lot, _sym_info
from tests.planner.test_optimizer_stages import _lot, _portfolio, _mapping, _equivalents


def test_large_preference_cannot_move_the_financial_only_allocation():
    cfg = _config()
    lot = _stk_lot('SMALL', 1000, 100)
    info = replace(_sym_info('SMALL', 1000, 100, 0, 1), gaining_lots=(lot,))
    data = ProblemData.build([], [], {'SMALL': info}, {'US': D(5000), 'Bonds': D(5000)},
                             {'US': D('.6'), 'Bonds': D('.4')}, cfg, D(1000), 1_000_000,
                             [('VTI', 'US'), ('BND', 'Bonds')])
    data = replace(data, allocation_anchor={'US': 5700, 'Bonds': 5000})
    result = build_and_solve(data, D(11000), D(0), D(0))
    assert result.solver_status == 'optimal'
    assert result.consolidations == ('SMALL',)
    assert float(result.buys['US']) - 1000 == pytest.approx(700, abs=.02)
    assert float(result.buys.get('Bonds', 0)) == pytest.approx(0, abs=.02)


def execution_fixture(*, cash=2400, mixed=False):
    book = _portfolio([_lot('VTI', 100, 8000, 100), _lot('BND', 50, 4000, 100)], cash=cash)
    cfg = _config(min_cash_reserve=D(2000), buy_limit_buffer=D('.005'))
    weights = {'US': D('.6'), 'Bonds': D('.4')} if mixed else {'US': D(1)}
    mapping = SymbolMapping({'VTI': weights, 'BND': {'Bonds': D(1)}}, {}, True)
    before = {'US': 6000, 'Bonds': 9000} if mixed else {'US': 10000, 'Bonds': 5000}
    anchor = {c: dollars + 300 * float(weights.get(c, 0)) for c, dollars in before.items()}
    plan = TradePlan((), (BuyAction('VTI', 'US', 300, tuple(weights.items())),), anchor,
                     0, 0, 0, 0, 0, 0, 'optimal', allocation_anchor=anchor)
    return plan, book, cfg, mapping


@pytest.mark.parametrize('mixed', [False, True])
def test_whole_share_orders_match_all_exposures_and_preserve_reserve(mixed):
    plan, book, cfg, mapping = execution_fixture(mixed=mixed)
    orders = compute_buy_orders(plan, book, cfg)
    assert orders[0].shares == 3
    result = finalize_buy_orders(plan, book, orders, cfg, mapping, cfg.allocations['test'])
    for cls, anchor in result.allocation_anchor.items():
        assert result.post_trade_allocation[cls] == pytest.approx(anchor)
    assert result.post_trade_allocation['Cash'] >= 2000
    assert not validate_plan(result, portfolio=book, config=cfg)
    # A matching table cannot hide mismatching actual orders.
    tampered = replace(result, buys=(replace(result.buys[0], dollars=1000),))
    assert any(v.kind == 'allocation_match' for v in validate_plan(tampered))


@pytest.mark.parametrize('anchor', [None, {'US': 10150}])
def test_fitted_basket_cost_uses_whole_shares_and_eligible_bound(anchor):
    from src.planner.optimizer import OptimizerInputs, compute_optimal_actions

    book = _portfolio([_lot('VTI', 100, 8000, 100)], cash=250)
    target = {'US': D(1)}
    config = _config(allocations={'test': target}, eligible_funds=['VTI'])
    mapping = _mapping()
    inputs = OptimizerInputs(book, mapping, _equivalents(), config, target, allocation_anchor=anchor)
    proposed = compute_optimal_actions(inputs)
    assert proposed.diagnostics['coverage'] == 'eligible_lots'
    orders = compute_buy_orders(proposed, book, config)
    assert len(orders) == 1
    fitted = finalize_buy_orders(proposed, book, orders, config, mapping, target)
    assert 'closing_search' not in fitted.verification_context
    assert fitted.verification_receipt['status'] in {'verified', 'limited'}
    closing = fitted.diagnostics['closing_objective']
    assert closing['scope'] == 'eligible_lots_at_marks'
    assert closing['valuation'] == 'search_model_at_marks'
    assert closing['status'] == 'priced'
    assert closing['economic_cost_usd'] == pytest.approx(sum(closing['components_usd'].values()))
    assert closing['gap_usd'] == pytest.approx(closing['economic_cost_usd'] - closing['lower_bound_usd'])
    assert closing['components_usd']['idle_cash'] == pytest.approx(-100 * orders[0].shares * CASH_DRAG_RATE)
    if anchor:
        assert fitted.post_trade_allocation['US'] != anchor['US']
        assert closing['lower_bound_usd'] < proposed.diagnostics['lower_bound']
    else:
        assert orders[0].shares == 2


def test_fitted_basket_missing_eligible_bound_stays_unavailable(monkeypatch):
    from src.planner.optimizer import native

    plan, *_ = execution_fixture()
    plan = replace(plan, diagnostics={'coverage': 'eligible_lots', 'lower_bound': 10.})
    monkeypatch.setattr(native, 'invoke', lambda *_: {'diagnostics': dict(
        coverage='fixed_basket', checks=['verified'], economic_cost_usd=12.,
        components_usd={'positions': 12.}, approximation_usd=0.)})
    closing = native.reprice_closing_objective(plan, [], dict(
        request={}, consolidation_indices={}, restrictions={}, eligible_bounds={}))
    assert closing['status'] == 'unavailable'
    assert closing['economic_cost_usd'] == 12.
    assert closing['lower_bound_usd'] is None
    assert closing['gap_usd'] is None


def test_fitted_baskets_can_share_only_the_same_limit_to_mark_bound(monkeypatch):
    from src.planner.optimizer import BuyOrder, native

    plan, *_ = execution_fixture()
    model = dict(request={}, consolidation_indices={}, restrictions={}, eligible_bounds={})
    order = BuyOrder('VTI', 'US', 3, D(100), D(102), D(306))
    calls = []

    def price(operation, request):
        calls.append(request)
        lower_bound = None if request['skip_eligible_bound'] else 10.
        return {'diagnostics': dict(coverage='fixed_basket', checks=['verified'],
                                    eligible_lower_bound=lower_bound, economic_cost_usd=12.,
                                    components_usd={'positions': 12.}, approximation_usd=0.)}

    monkeypatch.setattr(native, 'invoke', price)
    for selected in (order, replace(order, shares=4), replace(order, limit_price=D(103))):
        assert native.reprice_closing_objective(plan, [selected], model)['gap_usd'] == 2.
    assert [call['skip_eligible_bound'] for call in calls] == [False, True, False]
    assert calls[1]['fixed']['buy_dollars'] == {'VTI': 400.}
    assert calls[2]['fixed']['limit_ratios'] == {'VTI': 1.03}


def test_fitted_mark_objective_prices_a_new_position():
    from src.planner.optimizer import BuyOrder, OptimizerInputs, compute_optimal_actions

    book = _portfolio([], cash=10000)
    target = {'US': D(1)}
    config = _config(allocations={'test': target}, eligible_funds=['VTI'], position_hassle_usd=D(40))
    mapping = _mapping()
    proposed = compute_optimal_actions(OptimizerInputs(book, mapping, _equivalents(), config, target))
    assert proposed.buys[0].symbol == 'VTI'
    order = BuyOrder('VTI', 'US', 96, D(100), D(103), D(9888))
    fitted = finalize_buy_orders(proposed, book, [order], config, mapping, target)
    assert fitted.diagnostics['closing_objective']['components_usd']['positions'] == 40


def test_unfundable_matched_orders_fail_instead_of_selling_allocation_progress():
    plan, book, cfg, _ = execution_fixture(cash=2050)
    with pytest.raises(ValueError, match='preserve allocation'):
        compute_buy_orders(plan, book, cfg)


def test_public_transition_rejects_retired_bonus(monkeypatch):
    from src.planner.optimizer import OptimizerInputs
    import src.planner.transition as transition
    _, book, cfg, mapping = execution_fixture()
    monkeypatch.setattr(transition, 'compute_optimal_actions', lambda i: pytest.fail('must not solve'))
    inputs = OptimizerInputs(book, mapping, _equivalents(), cfg, cfg.allocations['test'], simplification_value=150)
    with pytest.raises(ValueError, match='bonuses are retired'):
        compute_transition_plan(inputs)
    with pytest.raises(ValueError, match='bonuses are retired'):
        compute_transition_plan(replace(inputs, simplification_value=None,
                                       config=replace(cfg, simplification_value_per_symbol=D(150))))


def test_no_simplification_has_no_second_solve(monkeypatch):
    from src.planner.optimizer import OptimizerInputs
    import src.planner.transition as transition
    plan, book, cfg, mapping = execution_fixture()
    calls = []
    monkeypatch.setattr(transition, 'compute_optimal_actions', lambda i: calls.append(i) or plan)
    inputs = OptimizerInputs(book, mapping, _equivalents(), cfg, cfg.allocations['test'], simplification_value=0)
    assert compute_transition_plan(inputs) is plan
    assert calls == [inputs]


def test_foreign_cash_cannot_fund_allocation_matched_orders():
    from src.planner.types import Cash
    plan, book, cfg, _ = execution_fixture()
    book = replace(book, cash=Cash('USD', D(2400), (('USD', D(2050)), ('CAD', D(525)))))
    with pytest.raises(ValueError, match='preserve allocation'):
        compute_buy_orders(plan, book, cfg)
    assert book.total_value == D(17400)


def test_owner_stated_position_hassle_reaches_the_solver(monkeypatch):
    """position_hassle_usd is the owner's own $/position preference, not the retired bonus."""
    from src.planner.optimizer import OptimizerInputs
    import src.planner.transition as transition
    plan, book, cfg, mapping = execution_fixture()
    seen = []
    monkeypatch.setattr(transition, 'compute_optimal_actions', lambda i: seen.append(i.simplification_value) or plan)
    inputs = OptimizerInputs(book, mapping, _equivalents(), replace(cfg, position_hassle_usd=D(50)),
                             cfg.allocations['test'])
    compute_transition_plan(inputs)
    assert seen == [50.0]
    with pytest.raises(ValueError, match='non-negative'):
        compute_transition_plan(replace(inputs, config=replace(cfg, position_hassle_usd=D(-1))))


def test_position_hassle_reaches_solver_without_the_transition_wrapper(monkeypatch):
    """`rebalance propose` calls compute_optimal_actions directly; the value must still apply."""
    from src.planner.optimizer import OptimizerInputs, compute_optimal_actions
    import src.planner.optimizer.orchestrator as orchestrator
    _, book, cfg, mapping = execution_fixture()
    seen = []

    def capture(**kwargs):
        seen.append(kwargs['simplification_value'])
        raise RuntimeError('captured')
    monkeypatch.setattr(orchestrator, 'build_problem', capture)
    inputs = OptimizerInputs(book, mapping, _equivalents(), replace(cfg, position_hassle_usd=D(50)),
                             cfg.allocations['test'])
    with pytest.raises(RuntimeError, match='captured'):
        compute_optimal_actions(inputs)
    assert seen == [50.0]
