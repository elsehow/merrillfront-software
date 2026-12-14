from types import SimpleNamespace
import pytest
from tests.service.test_household_comparison import setup
from src.planner.service import state
from src.planner.service import commands as routes
from src.planner import joint_proposals, plan_allocation, merrillfront_trades, joint_store


def storage(monkeypatch):
    calls=[]
    monkeypatch.setattr(state,'_input_files',lambda:[])
    monkeypatch.setattr(joint_store,'sources',lambda *a:{})
    monkeypatch.setattr(joint_store,'retain',lambda *a:calls.append(a))
    return calls


@pytest.mark.parametrize('mode', ['selected', 'policy_neighborhood'])
def test_joint_endpoint_binds_saved_targets_and_retains_exact_objects(monkeypatch, mode):
    client, _ = setup(monkeypatch)
    persisted=storage(monkeypatch)
    state.CONFIG.default_allocation = 'merrillfront'
    receipt = dict(context_id='context', allocation_id='allocation', selection_id='selection', selected=['life'])
    snapshot = dict(as_of='2026-10-05', book_sha256='book')
    monkeypatch.setattr(plan_allocation, 'snapshot', lambda *args: dict(snapshot))
    shared = SimpleNamespace(active_target=lambda *args: dict(receipt), digest=lambda x: 'proposal')
    if mode == 'policy_neighborhood':
        receipt.update(proposal_mode=mode, policy_search={'neighborhood':'all_single_fork_grid_moves'})
        shared.proposal_target = lambda *args, **kwargs: shared.active_target(*args)
    monkeypatch.setattr(merrillfront_trades, 'module', lambda _: shared)
    monkeypatch.setattr(joint_proposals, 'allocation_inputs', lambda r, f: ({'60': 'inputs'}, '60', []))
    plans, orders = {'baseline': object()}, {'baseline': object()}
    calls = []
    def build(inputs, reference, **kwargs):
        calls.append((inputs, reference, kwargs))
        return plans, orders, dict(excluded_roots=[], recommendation_eligible=False, execution_authority=False,
                                  **({'policy_search':kwargs['policy_search']} if 'policy_search' in kwargs else {}))
    monkeypatch.setattr(joint_proposals, 'build', build)
    def forbidden(*args, **kwargs):
        raise AssertionError('Preparation cannot publish or run native scoring')
    monkeypatch.setattr(state, '_publish_household_selection', forbidden)
    command = dict(context_id='context', allocation_id='allocation')
    if mode != 'selected': command['proposal_mode'] = mode
    response = client.post('/api/optimizer/joint-proposals', json=command)
    assert response.status_code == 200, response.json
    assert response.json['proposal_id'] == 'proposal'
    assert response.json['recommendation_eligible'] is False
    retained = routes._joint_preparation['proposal']
    assert retained[1] is plans and retained[2] is orders
    assert persisted[0][2] is plans and persisted[0][3] is orders
    assert calls[0][2]['book_sha256'] == 'book'
    if mode != 'selected':
        assert response.json['proposal_mode'] == mode
        assert response.json['policy_search'] == receipt['policy_search']
        assert calls[0][2]['policy_search'] == receipt['policy_search']
    assert client.post('/api/optimizer/joint-proposals', json={**command, 'target': {'US': 1}}).status_code == 422
    assert client.post('/api/optimizer/joint-proposals', json={**command, 'context_id': 'old'}).status_code == 422
    assert len(calls) == 1
    shared.active_target = lambda *args: dict(receipt, allocation_id='changed') if len(calls)>1 else dict(receipt)
    response = client.post('/api/optimizer/joint-proposals', json=command)
    assert response.status_code == 422
    assert 'changed during' in response.json['error']
    assert routes._joint_preparation['proposal'] is retained


@pytest.mark.parametrize('mode', ['selected', 'policy_neighborhood'])
def test_refinement_endpoint_retains_the_new_objects_and_refuses_stale_inputs(monkeypatch, mode):
    client, _ = setup(monkeypatch)
    persisted=storage(monkeypatch)
    receipt = dict(context_id='context', allocation_id='allocation', selection_id='selection', selected=['life'])
    shared = SimpleNamespace(active_target=lambda *args: dict(receipt), digest=lambda _: 'refined')
    if mode != 'selected':
        receipt['proposal_mode'] = mode
        shared.proposal_target = lambda *args, **kwargs: shared.active_target(*args)
    monkeypatch.setattr(merrillfront_trades, 'module', lambda _: shared)
    monkeypatch.setattr(plan_allocation, 'snapshot', lambda *args: {})
    plans, orders, inputs = {'baseline':object()}, {'baseline':object()}, {'60':object()}
    envelope = dict(receipt, proposal_id='original')
    monkeypatch.setattr(routes, '_joint_preparation', {'original': (state._state,plans,orders,envelope,inputs)})
    next_plans, next_orders = {**plans, 'new':object()}, {**orders, 'new':object()}
    calls = []
    def refine(*args):
        calls.append(args)
        return next_plans, next_orders, dict(receipt, refinement=dict(source_id='baseline'))
    monkeypatch.setattr(joint_proposals, 'refine', refine)
    def forbidden(*a, **k): raise AssertionError('Refinement cannot publish')
    monkeypatch.setattr(state, '_publish_household_selection', forbidden)
    response = client.post('/api/optimizer/joint-refine', json=dict(proposal_id='original',source_id='baseline'))
    assert response.status_code == 200, response.json
    assert response.json['added'] and response.json['proposals']['proposal_id'] == 'refined'
    assert routes._joint_preparation['refined'][1] is next_plans
    assert routes._joint_preparation['refined'][2] is next_orders
    assert persisted[0][2] is next_plans and persisted[0][3] is next_orders
    assert calls[0] == (inputs, plans, orders, envelope, 'baseline')
    assert client.post('/api/optimizer/joint-refine', json=dict(proposal_id='original',source_id='baseline')).status_code == 422
    shared.active_target = lambda *args: dict(receipt, selected=['other-life'])
    assert client.post('/api/optimizer/joint-refine', json=dict(proposal_id='refined',source_id='new')).status_code == 422
    assert len(calls) == 1
