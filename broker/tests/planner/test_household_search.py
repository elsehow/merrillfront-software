"""Broker proposals cannot substitute the tax-aware plan for a failed baseline."""
import pytest
def test_failed_feasible_baseline_has_no_tax_aware_fallback(monkeypatch):
    """Failure must propagate without publishing the tax-aware challenger."""
    from dataclasses import replace
    from decimal import Decimal as D
    from types import SimpleNamespace
    from src.planner import household_search as search
    from src.planner.optimizer import OptimizerInputs
    from src.planner.optimizer.trade_plan import SellAction
    from tests.planner.test_transition_allocation import execution_fixture
    from tests.planner.test_optimizer_stages import _equivalents
    plan, book, config, mapping = execution_fixture()
    plan = replace(plan, sells=(SellAction('LOSS', 'US', 100, -50, 0, 'harvest', 1),),
                   total_losses_harvested=50)
    inputs = OptimizerInputs(book, mapping, _equivalents(), config, config.allocations['test'])
    baseline_orders = [object()]
    monkeypatch.setattr(search, 'classify', lambda *a: SimpleNamespace(symbol_infos={}))
    calls = []
    def solve(candidate):
        calls.append(candidate)
        assert candidate.config is config
        assert candidate.config.min_cash_reserve == D(2000)
        assert candidate.minimum_turnover
        assert candidate.allocation_anchor == plan.post_trade_allocation
        raise ValueError('Synthetic allocation-only control infeasible')
    monkeypatch.setattr(search, 'compute_optimal_actions', solve)
    with pytest.raises(ValueError, match='Synthetic allocation-only control infeasible'):
        search.build_candidates(inputs, baseline=(plan, baseline_orders))
    assert len(calls) == 1


def test_generated_baseline_is_separate_from_tax_aware_challenger(monkeypatch):
    from types import SimpleNamespace
    from src.planner import household_search as search
    from src.planner.optimizer import OptimizerInputs
    from tests.planner.test_transition_allocation import execution_fixture
    from tests.planner.test_optimizer_stages import _equivalents
    plan, book, config, mapping = execution_fixture()
    inputs = OptimizerInputs(book, mapping, _equivalents(), config, config.allocations['test'])
    monkeypatch.setattr(search, 'classify', lambda *a: SimpleNamespace(symbol_infos={}))
    calls = []
    def solve(candidate):
        calls.append(candidate)
        if len(calls) > 2:
            raise ValueError('No synthetic control')
        assert candidate.allocation_only is False
        assert candidate.minimum_turnover == (len(calls) == 2)
        assert candidate.allocation_anchor == ({k:v for k,v in plan.post_trade_allocation.items() if k != 'Cash'} if len(calls) == 2 else None)
        assert candidate.config is config
        return plan
    monkeypatch.setattr(search, 'compute_optimal_actions', solve)
    monkeypatch.setattr(search, 'compute_buy_orders', lambda *a: [])
    monkeypatch.setattr(search, 'finalize_buy_orders', lambda *a: plan)
    # Use a valid reserve in the small synthetic post-trade book.
    plan.post_trade_allocation['Cash'] = 2000
    plans, _, _ = search.build_candidates(inputs)
    assert plans['reference'] is plan
    assert plans['baseline'] is plan


def test_search_transports_inputs_without_ranking_or_fallback(monkeypatch):
    from src.planner import merrillfront_trades, household_search
    from types import SimpleNamespace
    expected = {'recommendation': {'selected_candidate': {'id': 'native_choice'}}}
    seen = []
    def recommend(*args):
        seen.append(args)
        return expected
    monkeypatch.setattr(merrillfront_trades, 'module', lambda name: SimpleNamespace(recommend=recommend))
    assert household_search.score_candidates('request', 'plan', 'proposals', 16, mandate='mandate') is expected
    assert seen == [('request', 'plan', 'proposals', 'mandate', 16)]


def test_minimum_turnover_does_not_harvest_unneeded_losses():
    from dataclasses import replace
    from decimal import Decimal as D
    from tests.planner.test_optimizer import _config, _etf_lot
    from src.planner.optimizer import ProblemData, build_and_solve
    data = ProblemData.build([], [], {}, {'US':D(6000),'Bonds':D(4000)},
        {'US':D('.6'),'Bonds':D('.4')}, _config(), D(0), 0,
        [('VTI','US'),('BND','Bonds')],
        etf_rebal_lots=[_etf_lot('VTI',6000,-1000,'US')])
    data = replace(data, minimum_turnover=True)
    result = build_and_solve(data,D(10000),D(0),D(80000))
    assert result.solver_status == 'optimal'
    assert not result.etf_rebal_sells
    assert sum(result.buys.values()) == 0


def test_minimum_turnover_sells_only_required_rebalance_amount():
    from dataclasses import replace
    from decimal import Decimal as D
    from tests.planner.test_optimizer import _config, _etf_lot
    from src.planner.optimizer import ProblemData, build_and_solve
    data = ProblemData.build([], [], {}, {'US':D(7000),'Bonds':D(3000)},
        {'US':D('.6'),'Bonds':D('.4')}, _config(commission_per_share=D(0),min_commission=D(0),estimated_spread_pct=D(0)), D(0), 0,
        [('BND','Bonds')], cashflow_bond_floor=4000,
        etf_rebal_lots=[_etf_lot('VTI',7000,-1000,'US')])
    result = build_and_solve(replace(data,minimum_turnover=True),D(10000),D(0),D(80000))
    assert result.solver_status == 'optimal'
    assert float(result.buys['Bonds']) == pytest.approx(1000)
    assert sum(float(s.market_value) for s in result.etf_rebal_sells) == pytest.approx(1000)


def test_lot_neighbor_materializes_exact_broker_basis_and_keeps_orders(monkeypatch):
    from dataclasses import replace
    from decimal import Decimal as D
    from types import SimpleNamespace
    from src.planner import household_search as search
    from src.planner.config import SymbolMapping
    from src.planner.optimizer.trade_plan import TradePlan, SellAction
    from src.planner.household_scoring import make_request
    from tests.planner.test_optimizer import _config
    from tests.planner.test_optimizer_stages import _lot, _portfolio, _equivalents
    book=_portfolio([_lot('VTI',100,8000,100),_lot('VTI',100,11000,100)],cash=2400)
    cfg=_config(min_cash_reserve=D(2000))
    mapping=SymbolMapping({'VTI':{'US':D(1)}},{},True)
    plan=TradePlan((SellAction('VTI','US',500,100,0,'rebal_sell',5),),(),{'US':19500},0,0,0,0,100,0,'optimal',allocation_anchor={'US':19500})
    inputs=SimpleNamespace(portfolio=book,config=cfg,mapping=mapping,target_allocation={'US':D(1)},joint_tax=None,equivalents=_equivalents())
    model=SimpleNamespace(fx=1.3,ca_gain_per_lot=[2600,-1300])
    plans={'baseline':plan,'reference':plan};orders={'baseline':[],'reference':[]}
    proposals={'candidates':[],'excluded':[]}
    request=make_request(book,model,plans,'broker','2026-10-06','a'*64)
    assert search.add_lot_neighbors(inputs,plans,orders,proposals,request)
    candidate=plans[proposals['candidates'][0]['id']]
    assert candidate.sells[0].lot_idx==1
    assert candidate.sells[0].quantity==pytest.approx(5)
    assert candidate.sells[0].pnl==pytest.approx(-50)
    assert candidate.total_losses_harvested==pytest.approx(50)
    assert candidate.post_trade_allocation['US']==pytest.approx(19500)
    assert candidate.post_trade_allocation['Cash']>=2000
    assert candidate.net_benefit==candidate.tax_alpha==0
    wire=make_request(book,model,{'candidate':candidate},'broker','2026-10-06','a'*64)
    assert wire['candidates'][0]['sales']==[dict(lot=1,fraction=.05)]
