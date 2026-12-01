"""One reviewed plan and the hold baseline through native household scoring."""
from types import SimpleNamespace
from datetime import date
from decimal import Decimal

from web import create_app, state
from web.routes import portfolio as routes
from src.planner.optimizer import joint_tax
from src.planner import household_scoring
from tests.planner.test_household_scoring import fixture
from src.planner.types import TaxLot, Portfolio, Cash
from src.planner.config import SymbolMapping
from src.planner.optimizer.trade_plan import SellAction, BuyAction, TradePlan


def setup(monkeypatch):
    # Exercise mocked private handlers without changing demo's route restrictions.
    monkeypatch.setenv('MERRILLFRONT_MODE', 'private')
    monkeypatch.setattr(state.clock, 'today', lambda: date(2026,10,5))
    _, model = fixture()
    book = Portfolio((TaxLot('VTI',Decimal(100),Decimal(8000),date(2020,1,1),Decimal(100),date(2020,1,1)),),
                     Cash('USD',Decimal(2000)), (), (), date(2026,10,2),price_as_of='2026-10-05')
    s = SimpleNamespace(portfolio=book,csv_mtimes=('synthetic',),ytd=None)
    before,_=model.assess(0,0,0); after,_=model.assess(0,1000,-1500)
    plan=TradePlan(post_trade_allocation={'US':5000,'Bonds':4000,'Cash':2995},
                         allocation_before={'US':10000,'Bonds':0}, allocation_anchor={'US':5000,'Bonds':4000}, allocation_tolerance={'US':100,'Bonds':100},
                         cashflow_bond_floor=0, net_benefit=0, tax_alpha=0, total_losses_harvested=0, total_gains_realized=1000, sells=[SellAction('VTI','US',5000,1000,0,'sell',50)],
                         buys=[BuyAction('VGSH','Bonds',4000,quantity=80)],transaction_cost=5,solver_status='optimal',
                         tax_scenarios={'us_incremental_tax_usd':after['us_tax']-before['us_tax'],
                                        'ca':{'reference':{'ca_incremental_tax_cad':after['ca_tax_cad']-before['ca_tax_cad']}}})
    monkeypatch.setattr(state,'_state',s)
    monkeypatch.setattr(state,'_get_state',lambda:s)
    monkeypatch.setattr(state,'_csv_mtimes',lambda:s.csv_mtimes)
    monkeypatch.setattr(state,'CONFIG',SimpleNamespace(default_allocation='target',allocations={'target':{'US':Decimal(1)}},simplification_value_per_symbol=0,risk_aversion=1,facts=SimpleNamespace(account='broker',plan_path='plan.yaml')))
    monkeypatch.setattr(state,'MAPPING',SymbolMapping({'VTI':{'US':Decimal(1)},'VGSH':{'Bonds':Decimal(1)}},{},True))
    monkeypatch.setattr(state,'_get_dividend_view',lambda s:SimpleNamespace(projected_eoy=1000,projected_capital_gains=0,projected_qualified=500))
    calls=[]
    def opt(s,name,target,preference):
        calls.append(preference)
        return SimpleNamespace(plan=plan,buy_orders=[])
    monkeypatch.setattr(state,'_get_opt',opt)
    monkeypatch.setattr(joint_tax,'load_joint_tax',lambda *a,**kw:model)
    import src.planner.plan_review as review
    monkeypatch.setattr(review,'review_plan',lambda *a:{'export_blockers':[]})
    monkeypatch.setattr(routes,'_aggregate_sells_from_plan',lambda *a:{})
    monkeypatch.setattr(household_scoring,'evaluate',lambda *a: {'engine':'merrillfront-household-score-v1'})
    return create_app().test_client(),calls


def test_one_batch_preserves_exact_finalized_candidates(monkeypatch):
    client,calls=setup(monkeypatch)
    requests=[]
    def evaluate(payload, *args):
        requests.append(payload)
        return {'engine':'merrillfront-household-score-v1'}
    monkeypatch.setattr(household_scoring,'evaluate',evaluate)
    response=client.get('/api/optimizer/household-comparison?n_paths=16&as_of=2026-10-05')
    assert response.status_code==200,response.json
    assert calls==[0]
    assert len(requests)==1
    assert [c['id'] for c in requests[0]['candidates']]==['plan']
    assert requests[0]['candidates'][0]['sales']==[{'lot':0,'fraction':.5}]


def test_changed_snapshot_is_refused(monkeypatch):
    client,_=setup(monkeypatch)
    monkeypatch.setattr(state,'_csv_mtimes',lambda:('new-snapshot',))
    response=client.get('/api/optimizer/household-comparison?n_paths=16&as_of=2026-10-05')
    assert response.status_code==422
    assert 'changed during scoring' in response.json['error']


def test_native_failure_has_no_account_only_fallback(monkeypatch):
    client,_=setup(monkeypatch)
    def unavailable(*args):
        raise ValueError('Native household scoring unavailable')
    monkeypatch.setattr(household_scoring,'evaluate',unavailable)
    response=client.get('/api/optimizer/household-comparison')
    assert response.status_code==422
    assert 'Native household' in response.json['error']
    assert client.get('/api/optimizer/wealth-comparison').status_code==410


def test_bounded_request_fails_before_loading_private_data(monkeypatch):
    client,_=setup(monkeypatch)
    monkeypatch.setattr(state,'_get_state',lambda: (_ for _ in ()).throw(AssertionError('must not read')))
    assert client.get('/api/optimizer/household-comparison?n_paths=10001').status_code==422


def test_nonoptimal_plan_is_refused_before_simulation(monkeypatch):
    from dataclasses import replace
    client,_=setup(monkeypatch)
    real=state._get_opt
    def changed(s,name,target,preference):
        opt=real(s,name,target,preference)
        opt.plan=replace(opt.plan,solver_status='infeasible')
        return opt
    monkeypatch.setattr(state,'_get_opt',changed)
    monkeypatch.setattr(household_scoring,'evaluate',lambda *a: (_ for _ in ()).throw(AssertionError('must not simulate')))
    response=client.get('/api/optimizer/household-comparison?n_paths=16')
    assert response.status_code==422
    assert 'finalized plan must be optimal' in response.json['error']


def test_legacy_bonus_cannot_select_a_different_plan(monkeypatch):
    client,calls=setup(monkeypatch)
    for endpoint in ('optimizer','optimizer/household-comparison','plan/review','basket/sells','basket/buys'):
        response=client.get('/api/'+endpoint+'?simplification=150')
        assert response.status_code==422
        assert 'bonuses are retired' in response.json['error']
    assert calls==[]


def test_historical_preview_cannot_relabel_current_household(monkeypatch):
    client,calls=setup(monkeypatch)
    response=client.get('/api/optimizer/household-comparison?as_of=2026-09-04')
    assert response.status_code==422
    assert 'opening snapshot' in response.json['error']
    assert calls==[]


def search_setup(monkeypatch):
    # These tests cover the legacy private handler with a fake native service.
    # The shared native evaluation mode deliberately refuses this endpoint.
    monkeypatch.delenv('MERRILLFRONT_NATIVE_EVALUATION', raising=False)
    from src.planner import household_search
    client,_=setup(monkeypatch)
    plan=state._get_opt(None,None,None,0).plan
    _,model=fixture()
    inputs=SimpleNamespace(joint_tax=SimpleNamespace(**{**model.__dict__,'provenance':'synthetic'}))
    monkeypatch.setattr(state,'_optimizer_inputs',lambda *args:inputs)
    monkeypatch.setattr(state,'_compute_opt',lambda *args:state.OptResult(plan,[]))
    monkeypatch.setattr(household_search,'build_candidates',lambda *args,**kwargs:({'reference':plan},{'reference':[]},{}))
    monkeypatch.setattr(household_search,'make_mandate',lambda *args:{})
    monkeypatch.setattr(household_search,'add_lot_neighbors',lambda *args,**kwargs:False)
    def scored(payload,*args,**kwargs):
        return {'search':{'recommended_id':'reference','selection_eligible':False},
            'recommendation':{'authority':'merrillfront-trade-recommend-v3','recommendation_id':'native-id','source_revision':payload['source_revision'],
                'selected_candidate':{**payload['candidates'][0],'cash_topup_usd':0.0}},
            'comparisons':{'plan_vs_baseline':{}},'exposures':{'candidates':{'plan':{}}}}
    monkeypatch.setattr(household_search,'score_candidates',scored)
    monkeypatch.setattr(state,'_check_household_selection',lambda result:None)
    monkeypatch.setattr(state,'_selection_key',lambda *args:('test-key',))
    monkeypatch.setattr(state,'_household_selection',{})
    return client


def test_search_publishes_exact_reviewable_plan_only_after_complete_scoring(monkeypatch):
    client=search_setup(monkeypatch)
    assert client.get('/api/optimizer/household-search').status_code in (404,405)
    response=client.post('/api/optimizer/household-search')
    assert response.status_code==200,response.json
    selected=state._household_selection[('test-key',)]
    assert selected.plan.source_revision
    assert selected.plan.sells[0].quantity==50
    assert response.json['tax_costs']==selected.plan.tax_scenarios


def test_native_mode_cannot_launch_the_legacy_search(monkeypatch):
    client=search_setup(monkeypatch)
    monkeypatch.setenv('MERRILLFRONT_NATIVE_EVALUATION','configured')
    def forbidden(*args):raise AssertionError('Native mode reached legacy planning')
    monkeypatch.setattr(state,'_get_state',forbidden)
    response=client.post('/api/optimizer/household-search')
    assert response.status_code==409
    assert 'shared native household search' in response.json['error']
    assert not state._household_selection


def test_native_pending_target_is_an_explicit_input_problem(monkeypatch):
    from src.planner import plan_allocation
    client=search_setup(monkeypatch)
    monkeypatch.setattr(state.CONFIG,'default_allocation','merrillfront')
    monkeypatch.setattr(plan_allocation,'target',lambda *args:dict(
        kind='native_recommendation_pending',reason='Recommendation pending'))
    response=client.post('/api/optimizer/household-search?allocation_id=old')
    assert response.status_code==422
    assert response.json['error']=='Recommendation pending'
    assert not state._household_selection


def test_search_cannot_publish_after_input_change(monkeypatch):
    client=search_setup(monkeypatch)
    monkeypatch.setattr(state,'_csv_mtimes',lambda:('changed',))
    assert client.post('/api/optimizer/household-search').status_code==422
    assert not state._household_selection


def test_search_cannot_publish_altered_native_basket(monkeypatch):
    from src.planner import household_search
    client=search_setup(monkeypatch)
    original=household_search.score_candidates
    def altered(*args,**kwargs):
        result=original(*args,**kwargs)
        result['recommendation']['selected_candidate']['sales'][0]['fraction']=.9
        return result
    # Deep copy in the fake native service, like real JSON transport.
    import copy
    def detached(*args,**kwargs):
        return altered(copy.deepcopy(args[0]),*args[1:],**kwargs)
    monkeypatch.setattr(household_search,'score_candidates',detached)
    assert client.post('/api/optimizer/household-search').status_code==422
    assert not state._household_selection


def test_both_surfaces_read_the_same_published_recommendation(monkeypatch):
    client=search_setup(monkeypatch)
    assert client.get('/api/optimizer/household-recommendation').json['status']=='not_evaluated'
    result=client.post('/api/optimizer/household-search')
    assert result.status_code==200,result.json
    assert client.get('/api/optimizer/household-recommendation').json==result.json


def test_stale_recommendation_cannot_be_read_or_exported(monkeypatch):
    import pytest
    client=search_setup(monkeypatch)
    assert client.post('/api/optimizer/household-search').status_code==200
    def stale(result):
        raise ValueError('Household recommendation is stale')
    monkeypatch.setattr(state,'_check_household_selection',stale)
    response=client.get('/api/optimizer/household-recommendation')
    assert response.status_code==422
    assert 'stale' in response.json['error']


def test_production_ignores_saved_weights_and_rejects_old_displayed_target(monkeypatch):
    from src.planner import plan_allocation
    from decimal import Decimal
    client,calls=setup(monkeypatch)
    state.CONFIG.default_allocation='merrillfront'
    state.CONFIG.allocations={'merrillfront':{'US':Decimal('.99')}}
    monkeypatch.setattr(plan_allocation,'target',lambda *a:dict(allocation_id='current',weights={'US':.6,'Bonds':.39}))
    with client.application.test_request_context('/api/optimizer'):
        name,target,_=routes._parse_target_args()
        assert name=='merrillfront:current'
        assert target=={'US':Decimal('.6'),'Bonds':Decimal('.39')}
    assert client.get('/api/optimizer?allocation_id=old').status_code==422
    assert client.get('/api/optimizer?target=equity96').status_code==422
    assert not calls


def test_production_has_no_saved_target_fallback_when_plan_is_stale(monkeypatch):
    from src.planner import plan_allocation
    client,calls=setup(monkeypatch)
    state.CONFIG.default_allocation='merrillfront'
    def stale(*a):raise ValueError('Plan and holdings differ')
    monkeypatch.setattr(plan_allocation,'target',stale)
    for endpoint in ['allocation','optimizer','optimizer/household-recommendation','plan/review','basket/sells','basket/buys']:
        response=client.get('/api/'+endpoint)
        assert response.status_code==422
        assert 'differ' in response.json['error']
    assert not calls


def test_selection_change_during_scoring_cannot_publish(monkeypatch):
    import pytest
    from src.planner import plan_allocation
    setup(monkeypatch)
    monkeypatch.setattr(plan_allocation,'target',lambda *a:dict(allocation_id='new'))
    with pytest.raises(ValueError,match='selection changed during scoring'):
        state._publish_household_selection(state._get_state(),'merrillfront:old',{},None)
