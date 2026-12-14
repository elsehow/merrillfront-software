"""Legacy household handlers: retired bonuses and the Plan target."""
from types import SimpleNamespace
from datetime import date
from decimal import Decimal

from src.planner.service import state
from tests.service.helpers import Client
from src.planner.service import commands as routes
from src.planner.optimizer import joint_tax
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
    return Client(),calls


def test_legacy_bonus_cannot_select_a_different_plan(monkeypatch):
    client,calls=setup(monkeypatch)
    for endpoint in ('plan/review','optimizer/household-recommendation'):
        response=client.get('/api/'+endpoint+'?simplification=150')
        assert response.status_code==422
        assert 'bonuses are retired' in response.json['error']
    assert calls==[]


def test_production_ignores_saved_weights_and_rejects_old_displayed_target(monkeypatch):
    from src.planner import plan_allocation
    from decimal import Decimal
    client,calls=setup(monkeypatch)
    state.CONFIG.default_allocation='merrillfront'
    state.CONFIG.allocations={'merrillfront':{'US':Decimal('.99')}}
    monkeypatch.setattr(plan_allocation,'target',lambda *a:dict(allocation_id='current',weights={'US':.6,'Bonds':.39}))
    name,target,_=routes._parse_target_args({})
    assert name=='merrillfront:current'
    assert target=={'US':Decimal('.6'),'Bonds':Decimal('.39')}
    assert client.get('/api/optimizer/household-recommendation?allocation_id=old').status_code==422
    assert client.get('/api/optimizer/household-recommendation?target=equity96').status_code==422
    assert not calls


def test_production_has_no_saved_target_fallback_when_plan_is_stale(monkeypatch):
    from src.planner import plan_allocation
    client,calls=setup(monkeypatch)
    state.CONFIG.default_allocation='merrillfront'
    def stale(*a):raise ValueError('Plan and holdings differ')
    monkeypatch.setattr(plan_allocation,'target',stale)
    for endpoint in ['optimizer/household-recommendation','plan/review']:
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
