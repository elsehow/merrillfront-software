"""Household proposals share one finalized tax-aware baseline."""
from dataclasses import replace

import pytest


@pytest.fixture
def baseline_inputs():
    from src.planner.optimizer import OptimizerInputs
    from tests.planner.test_optimizer_stages import _equivalents
    from tests.planner.test_transition_allocation import execution_fixture

    plan, book, config, mapping = execution_fixture()
    plan = replace(plan, buys=(replace(plan.buys[0], quantity=3),), allocation_anchor={},
                   post_trade_allocation={**plan.post_trade_allocation, 'Cash': 2000})
    inputs = OptimizerInputs(book, mapping, _equivalents(), config, config.allocations['test'],
                             simplification_value=45, required_exits=frozenset({'CONFIGURED'}))
    return plan, inputs


@pytest.mark.parametrize('status', ['optimal', 'infeasible'])
def test_supplied_baseline_is_kept_or_rejected_without_solving(monkeypatch, baseline_inputs, status):
    from src.planner import household_search as search
    from src.planner.orders import compute_buy_orders, finalize_buy_orders

    plan, inputs = baseline_inputs
    plan = replace(plan, solver_status=status)
    buys = compute_buy_orders(plan, inputs.portfolio, inputs.config)
    plan = finalize_buy_orders(plan, inputs.portfolio, buys, inputs.config,
                               inputs.mapping, inputs.target_allocation)
    monkeypatch.setattr(search, 'compute_optimal_actions', lambda _: pytest.fail('must reuse the supplied basket'))
    if status == 'infeasible':
        with pytest.raises(ValueError, match='tax-aware baseline'):
            search.build_candidates(inputs, baseline=(plan, buys), baseline_only=True)
    else:
        plans, orders, proposals = search.build_candidates(inputs, baseline=(plan, buys), baseline_only=True)
        assert list(plans) == list(orders) == ['baseline']
        assert plans['baseline'] is plan
        assert orders['baseline'] is buys
        assert proposals['baseline_kind'] == 'tax_aware'


def test_solve_once_for_baseline_and_keep_distinct_anchored_challengers(monkeypatch, baseline_inputs):
    from types import SimpleNamespace
    from src.planner import household_search as search, merrillfront_trades
    from src.planner.optimizer.trade_plan import SellAction

    baseline, inputs = baseline_inputs
    anchor = {k: v for k, v in baseline.post_trade_allocation.items() if k != 'Cash'}
    distinct = replace(baseline, sells=(SellAction('VTI', 'US', 100, 20, 0, 'rebal_sell', 1),))
    different_allocation = replace(distinct, post_trade_allocation={**anchor, 'US': 2000, 'Cash': 2000})
    monkeypatch.setattr(search, 'classify', lambda *a: SimpleNamespace(symbol_infos={}, deferred=()))
    groups = [('allocation_only', True, ()), ('exit', False, ('EXIT',)), ('bad_anchor', False, ('OTHER',))]
    monkeypatch.setattr(merrillfront_trades, 'module', lambda _: SimpleNamespace(schedule=lambda _: groups))
    calls = []

    def solve(candidate):
        calls.append(candidate)
        return (baseline, baseline, distinct, different_allocation)[len(calls) - 1]

    monkeypatch.setattr(search, 'compute_optimal_actions', solve)
    monkeypatch.setattr(search, 'compute_buy_orders', lambda *a: [])
    def finalize(plan, *args, household):
        assert household['allocation_anchor'] == ({} if len(calls) == 1 else
                                                    {k: str(v) for k, v in anchor.items()})
        if plan is different_allocation:
            raise ValueError('Executed allocation differs from the reference')
        return plan

    monkeypatch.setattr(search, 'finalize_buy_orders', finalize)
    plans, orders, proposals = search.build_candidates(inputs)
    assert calls == [
        inputs,
        replace(inputs, allocation_only=True, allocation_anchor=anchor),
        replace(inputs, allocation_anchor=anchor, required_exits=frozenset({'CONFIGURED', 'EXIT'})),
        replace(inputs, allocation_anchor=anchor, required_exits=frozenset({'CONFIGURED', 'OTHER'})),
    ]
    assert plans == {'baseline': baseline, 'exit': distinct}
    assert list(orders) == [c['id'] for c in proposals['candidates']] == ['baseline', 'exit']
    assert proposals['excluded'] == [
        {'id': 'allocation_only', 'reason': 'Finalized trades duplicate baseline'},
        {'id': 'bad_anchor', 'reason': 'Executed allocation differs from the reference'},
    ]


def test_native_household_check_enforces_an_independent_anchor(baseline_inputs):
    from src.planner.optimizer.errors import PostconditionViolation
    from src.planner.optimizer.verify import household_requirements
    from src.planner.orders import compute_buy_orders, finalize_buy_orders

    plan, inputs = baseline_inputs
    orders = compute_buy_orders(plan, inputs.portfolio, inputs.config)
    with pytest.raises(PostconditionViolation, match='Executed allocation differs from the reference'):
        finalize_buy_orders(plan, inputs.portfolio, orders, inputs.config, inputs.mapping, inputs.target_allocation,
                            household=household_requirements({'US': 11000}))


@pytest.mark.parametrize('joint', [False, True])
def test_lot_neighbor_materializes_exact_broker_basis_and_keeps_orders(joint):
    from decimal import Decimal as D
    from types import SimpleNamespace
    from src.planner import household_search as search
    from src.planner.config import SymbolMapping
    from src.planner.optimizer.trade_plan import TradePlan, SellAction
    from src.planner.household_scoring import make_request
    from tests.planner.test_optimizer import _config
    from tests.planner.test_optimizer_stages import _lot, _portfolio, _equivalents
    book=_portfolio([_lot('VTI',100,8000,100),replace(_lot('VTI',100,11000,100),lot_id='other'),
                     _lot('MSFT',2,400,100)],cash=2400)
    cfg=_config(min_cash_reserve=D(2000))
    mapping=SymbolMapping({'VTI':{'US':D(1)},'MSFT':{'US':D(1)}},{},True)
    unchanged_sale=SellAction('MSFT','US',200,-200,2,'harvest',2)
    plan=TradePlan((SellAction('VTI','US',500,100,0,'rebal_sell',5),unchanged_sale),
                   (),{'US':19500},0,0,0,200,100,0,'optimal')
    inputs=SimpleNamespace(portfolio=book,config=cfg,mapping=mapping,target_allocation={'US':D(1)},
                           joint_tax=None,equivalents=_equivalents(),allocation_anchor=None)
    if joint:
        from tests.planner.test_joint_tax_model import model as annual
        gains = {0: 2600., 1: 2600., 2: -274.}
        inputs.joint_tax = replace(annual(), ca_gain_per_lot=gains, ca_gain_low_per_lot=gains,
                                   ca_gain_high_per_lot=gains)
    model=SimpleNamespace(fx=1.3,ca_gain_per_lot=[2600,-1300,-260])
    plans={'baseline':plan};orders={'baseline':[]}
    proposals={'candidates':[],'excluded':[]}
    request=make_request(book,model,plans,'broker','2026-10-06','a'*64)
    assert search.add_lot_neighbors(inputs,plans,orders,proposals,request)
    candidate=plans[proposals['candidates'][0]['id']]
    assert candidate.sells[0].lot_idx==1
    assert candidate.sells[0].lot_id=='other'
    assert candidate.sells[1] is unchanged_sale
    assert candidate.solver_status=='substitution'
    if joint:
        assert candidate.verification_receipt['tax']
        assert candidate.tax_scenarios['engine_receipt']['after']['scope']=='proved_engine_year'
    assert candidate.sells[0].quantity==pytest.approx(5)
    assert candidate.sells[0].pnl==pytest.approx(-50)
    assert candidate.total_losses_harvested==pytest.approx(250)
    assert candidate.post_trade_allocation['US']==pytest.approx(19500)
    assert candidate.post_trade_allocation['Cash']>=2000
    assert candidate.net_benefit==candidate.tax_alpha==0
    wire=make_request(book,model,{'candidate':candidate},'broker','2026-10-06','a'*64,
                      orders_by_plan={'candidate': orders[proposals['candidates'][0]['id']]})
    assert wire['candidates'][0]['sales']==[dict(lot=1,fraction=.05),dict(lot=2,fraction=1)]
