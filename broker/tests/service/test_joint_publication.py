"""Exercise real retained orders through review/export; native eligibility is separate."""
from datetime import date
from decimal import Decimal
import json
from types import SimpleNamespace

from src.planner.service import state, joint
from tests.service.helpers import Client
from src.planner import joint_store,plan_allocation
from src.planner.config import SymbolMapping
from tests.planner.test_joint_store import prepared


def setup(tmp_path,monkeypatch):
    env,plan,orders,inputs,revision,_,_=prepared(tmp_path,monkeypatch)
    snapshot=dict(book_sha256='book',as_of=date.today().isoformat())
    _,_,review=joint_store.review('plan',env['proposal_id'],'baseline',inputs,snapshot,'selected',revision)
    wire=json.loads(json.dumps(review,default=float))
    record=dict(kind='household_joint_recommendation',schema_version=1,content_sha256='native-publication',
        context_id=env['context_id'],proposal_id=env['proposal_id'],selection_id='selected',root_label='60',
        candidate=env['opening_request']['candidates'][0],broker_review=wire,
        target=dict(allocation_id='allocation',weights=env['families']['60']['target_weights']),
        policy=dict(status='complete',policy_id='policy'),recommendation_eligible=True,execution_authority=False)
    publication=[record]
    shared=joint_store.module('allocation')
    monkeypatch.setattr(shared,'context',lambda *a:dict(id=env['context_id']))
    receipt=dict(record['target'],context_id=env['context_id'],selection_id='selected',
        acceptable_allocations=dict(candidates=[dict(label='60',feasible=True,policy={'status':'complete'},target=record['target'])]))
    monkeypatch.setattr(shared,'active_target',lambda *a:receipt)
    publisher=SimpleNamespace(selection=lambda *a:{},current=lambda *a:publication[0])
    monkeypatch.setattr(joint,'module',lambda name:shared if name=='allocation' else publisher)
    monkeypatch.setattr(plan_allocation,'snapshot',lambda *a:snapshot)
    s=SimpleNamespace(portfolio=inputs.portfolio,csv_mtimes=revision)
    monkeypatch.setattr(state,'_state',s);monkeypatch.setattr(state,'_get_state',lambda:s)
    monkeypatch.setattr(state,'_csv_mtimes',lambda:revision)
    monkeypatch.setattr(state,'_optimizer_inputs',lambda *a:inputs)
    monkeypatch.setattr(state,'CONFIG',SimpleNamespace(default_allocation='merrillfront',facts=SimpleNamespace(plan_path='plan'),
        min_cash_reserve=Decimal(2000),min_commission=Decimal(1),commission_per_share=Decimal('.005')))
    monkeypatch.setattr(state,'MAPPING',SymbolMapping({'VTI':{'US':Decimal(1)},'VGSH':{'Bonds':Decimal(1)}},{},True))
    def forbidden(*a,**k):raise AssertionError('Review/read/export must not rebuild the selected basket')
    monkeypatch.setattr(state,'_compute_opt',forbidden)
    return Client(),publication,receipt,plan,orders


def test_published_exact_basket_survives_empty_process_cache_and_drives_review(tmp_path,monkeypatch):
    client,publication,_,plan,orders=setup(tmp_path,monkeypatch)
    monkeypatch.setattr(state,'_household_selection',{})
    response=client.get('/api/optimizer/household-recommendation?allocation_id=allocation')
    assert response.status_code==200,response.json
    value=response.json
    assert value['publication']['content_sha256']=='native-publication'
    assert value['broker_review']['sells'][0]['quantity']==plan.sells[0].quantity
    assert value['broker_review']['buys'][0]['quantity']==orders[0].shares
    # Ordinary receipts keep JSON numbers, matching the former provider.
    assert value['broker_review']['review']['buys'][0]['limit_price'] == float(orders[0].limit_price)
    assert value['broker_review']['review']['tax_scenarios']['precise'] == float(plan.tax_scenarios['precise'])
    assert value['review']['household_recommendation_id']=='native-publication'
    assert any('household study' in s for s in value['review']['export_blockers'])
    identifier=value['review']['plan_id']
    reviewed=client.get('/api/plan/review?source=household&allocation_id=allocation&plan_id='+identifier)
    assert reviewed.status_code==200
    assert reviewed.json['specific_lots']==value['review']['specific_lots']
    # Downloaded plan reviews retain exact decimal strings.
    assert reviewed.json['buys'][0]['limit_price'] == str(orders[0].limit_price)
    assert reviewed.json['tax_scenarios']['precise'] == str(plan.tax_scenarios['precise'])
    publication[0]=None
    assert client.get('/api/optimizer/household-recommendation').json['status']=='not_evaluated'


def test_review_endpoint_rechecks_retained_objects_without_publication(tmp_path,monkeypatch):
    client,publication,receipt,_,_=setup(tmp_path,monkeypatch)
    record=publication[0]
    command=dict(proposal_id=record['proposal_id'],candidate_id='baseline',context_id=record['context_id'],selection_id='selected')
    response=client.post('/api/optimizer/joint-review',json=command)
    assert response.status_code==200,response.json
    assert response.json==record['broker_review']
    assert response.json['execution_authority'] is False
    receipt['selection_id']='changed'
    assert client.post('/api/optimizer/joint-review',json=command).status_code==422


def test_stale_display_and_changed_retained_review_block_orders(tmp_path,monkeypatch):
    client,publication,_,_,_=setup(tmp_path,monkeypatch)
    assert client.get('/api/optimizer/household-recommendation?allocation_id=old').status_code==422
    result=client.get('/api/optimizer/household-recommendation').json
    publication[0]['broker_review']['buys'][0]['quantity']+=1
    assert client.get('/api/optimizer/household-recommendation').status_code==422
    assert client.get('/api/plan/review?source=household&allocation_id=allocation&plan_id='+result['review']['plan_id']).status_code==422

def test_running_a_household_study_cannot_replace_the_default_rebalance(tmp_path, monkeypatch):
    client, _, _, plan, orders = setup(tmp_path, monkeypatch)
    monkeypatch.delenv('IBKR_REBALANCE_WORKSPACE', raising=False)
    study = client.get('/api/optimizer/household-recommendation').json['review']
    selected = state.OptResult(plan, orders)
    monkeypatch.setattr(state, '_compute_opt', lambda *args, **kwargs: selected)
    monkeypatch.setattr(state, '_household_selection', {('previous-study',): object()})
    from src.planner.plan_review import review_plan
    review = review_plan(plan, state._get_state().portfolio, orders)
    assert review['plan_id'] != study['plan_id']
    assert client.get('/api/plan/review?plan_id=' + review['plan_id']).status_code == 200
    assert client.get('/api/plan/review?plan_id=' + study['plan_id']).status_code == 409
