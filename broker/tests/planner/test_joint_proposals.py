from copy import deepcopy
from decimal import Decimal
from types import SimpleNamespace
import pytest

from src.planner import joint_proposals as joint


def setup(monkeypatch):
    portfolio = object()
    inputs = {root: SimpleNamespace(portfolio=portfolio, joint_tax=object(),
        target_allocation=dict(US=share, Bonds=1-share)) for root, share in [('60', .6), ('80', .8)]}
    generated = {}
    def build(value, **options):
        plans = dict(baseline=object())
        if not options.get('baseline_only'):
            plans['allocation_only'] = object()
        orders = {k: [object()] for k in plans}
        generated[id(value)] = (plans, orders)
        return plans, orders, dict(baseline_id='baseline', candidates=[dict(id=k) for k in plans], excluded=[])
    def request(portfolio, model, plans, account, as_of, revision, *, orders_by_plan):
        assert set(orders_by_plan) == set(plans)
        return dict(account=account, as_of=as_of, source_revision=revision,
            cash_usd=2000, lots=[dict(symbol='TEST', basis_usd=100)],
            candidates=[dict(id=k, sales=[dict(lot=0, fraction=.5 if k == 'baseline' else .25)],
                             buys=[], fees_usd=1) for k in plans])
    monkeypatch.setattr(joint.household_search, 'build_candidates', build)
    monkeypatch.setattr(joint.household_search, 'add_lot_neighbors', lambda *args: None)
    monkeypatch.setattr(joint.household_search, 'make_mandate', lambda i, plans: dict(
        allocation_anchor=dict(US=i.target_allocation['US']*1000),
        allocation_tolerances={k: dict(US=1) for k in plans}, cash_minimum_usd=2000))
    monkeypatch.setattr(joint.household_scoring, 'make_request', request)
    return inputs, generated


def call(inputs):
    return joint.build(inputs, '60', account='broker', as_of='2026-10-07',
                       context_id='context', book_sha256='book')


def test_each_allocation_preserves_its_executable_objects_and_native_mandate(monkeypatch):
    inputs, generated = setup(monkeypatch)
    plans, orders, result = call(inputs)
    assert not result['recommendation_eligible'] and not result['execution_authority']
    assert result['broker_book_sha256'] == 'book'
    assert result['opening_request']['source_revision'] == 'context'
    assert result['arm_roots'] == dict(hold='60', baseline='60', root_0_allocation_only='60',
                                     root_1_allocation_only='80', root_1_baseline='80')
    assert plans['baseline'] is generated[id(inputs['60'])][0]['baseline']
    assert orders['root_1_baseline'] is generated[id(inputs['80'])][1]['baseline']
    for root in inputs:
        family = result['families'][root]
        ids = {p['id'] for p in family['proposals']['candidates']}
        assert set(family['mandate']['allocation_tolerances']) == ids
        assert all(result['arm_roots'][key] == root for key in ids)
        assert family['target_weights'] == inputs[root].target_allocation
    assert len(result['opening_request']['candidates']) == len(plans) == 4
    assert not result['excluded_roots']


def test_infeasible_alternative_is_retained_but_reference_failure_cannot_fallback(monkeypatch):
    inputs, _ = setup(monkeypatch)
    original = joint.household_search.build_candidates
    def build(value):
        if value is inputs['80']: raise ValueError('synthetic infeasible target')
        return original(value)
    monkeypatch.setattr(joint.household_search, 'build_candidates', build)
    _, _, result = call(inputs)
    assert result['excluded_roots'] == [dict(root_label='80', reason='synthetic infeasible target')]
    monkeypatch.setattr(joint.household_search, 'build_candidates', lambda _: (_ for _ in ()).throw(ValueError('no baseline')))
    with pytest.raises(ValueError, match='reference allocation'): call(inputs)


def test_changed_opening_bases_or_portfolio_fail_before_joint_intake(monkeypatch):
    inputs, _ = setup(monkeypatch)
    original = joint.household_scoring.make_request
    def request(portfolio, model, *args, **kwargs):
        result = deepcopy(original(portfolio, model, *args, **kwargs))
        if model is inputs['80'].joint_tax: result['lots'][0]['basis_usd'] = 101
        return result
    monkeypatch.setattr(joint.household_scoring, 'make_request', request)
    with pytest.raises(ValueError, match='opening facts'): call(inputs)
    inputs['80'].portfolio = object()
    with pytest.raises(ValueError, match='one broker snapshot'): call(inputs)


def test_refinement_keeps_existing_orders_and_changes_only_the_selected_family(monkeypatch):
    inputs, _ = setup(monkeypatch)
    plans, orders, envelope = call(inputs)
    envelope['proposal_id'] = 'original'
    before = deepcopy(envelope)
    calls = []
    def neighbors(value, local_plans, local_orders, proposals, request, center, **options):
        calls.append((value, center, options))
        assert local_plans[center] is plans['root_1_allocation_only']
        local_plans['lot_refine_1_us_basis'] = object()
        local_orders['lot_refine_1_us_basis'] = local_orders[center]
        proposals['candidates'].append(dict(id='lot_refine_1_us_basis'))
        return True
    monkeypatch.setattr(joint.household_search, 'add_lot_neighbors', neighbors)
    next_plans, next_orders, updated = joint.refine(inputs, plans, orders, envelope, 'root_1_allocation_only')
    assert envelope == before
    assert all(next_plans[k] is plan for k,plan in plans.items())
    assert all(next_orders[k] is order for k,order in orders.items())
    assert updated['families']['60'] == before['families']['60']
    assert updated['arm_roots']['joint_lot_refine_1_us_basis'] == '80'
    assert updated['opening_request']['candidates'][:-1] == before['opening_request']['candidates']
    assert calls == [(inputs['80'], 'allocation_only', dict(refine=True, limit=4))]
    assert updated['refinement']['new_candidates'] == ['joint_lot_refine_1_us_basis']
    with pytest.raises(ValueError, match='one round'):
        joint.refine(inputs, next_plans, next_orders, updated, 'joint_lot_refine_1_us_basis')


def test_refinement_cannot_reprice_an_original_basket(monkeypatch):
    inputs, _ = setup(monkeypatch)
    plans, orders, envelope = call(inputs); envelope['proposal_id'] = 'original'
    def neighbors(value, local_plans, local_orders, proposals, *args, **options):
        local_plans['new'] = object(); local_orders['new'] = []
        proposals['candidates'].append(dict(id='new'))
        return True
    monkeypatch.setattr(joint.household_search, 'add_lot_neighbors', neighbors)
    original = joint.household_scoring.make_request
    def changed(*args, **kwargs):
        result = original(*args, **kwargs); result['candidates'][0]['fees_usd'] += 1
        return result
    monkeypatch.setattr(joint.household_scoring, 'make_request', changed)
    with pytest.raises(ValueError, match='existing finalized basket'):
        joint.refine(inputs, plans, orders, envelope, 'root_0_allocation_only')


def test_allocation_inputs_use_only_saved_complete_roots():
    from copy import deepcopy
    from src.planner.joint_proposals import allocation_inputs
    receipt = dict(context_id='c', selected=['life'], household_stock_percent=60)
    choices = dict(context_id='c', selected=['life'], candidates=[])
    receipt['acceptable_allocations'] = choices
    for label, percent in [('60', 60), ('80', 80)]:
        choices['candidates'].append(dict(label=label, household_stock_percent=percent,
            feasible=True, policy=dict(context_id='c', selected=['life'], root_label=label, status='complete'),
            target=dict(context_id='c', selected=['life'], weights=dict(US=percent/100, Bonds=1-percent/100))))
    calls = []
    def make(weights):
        calls.append(weights)
        return weights
    inputs, reference, excluded = allocation_inputs(receipt, make)
    assert reference == '60' and set(inputs) == {'60', '80'} and excluded == []
    assert inputs['60']['US'] == Decimal('.6')
    choices['candidates'][1]['policy']['status'] = 'continuation_not_evaluated'
    inputs, reference, excluded = allocation_inputs(receipt, make)
    assert set(inputs) == {'60'} and excluded[0]['root_label'] == '80'
    choices['candidates'][0]['policy']['status'] = 'continuation_not_evaluated'
    with pytest.raises(ValueError, match='reference conditional'):
        allocation_inputs(receipt, make)
    bad = deepcopy(receipt)
    bad['acceptable_allocations']['candidates'][0]['policy']['context_id'] = 'other'
    with pytest.raises(ValueError, match='allocation context'):
        allocation_inputs(bad, make)


def test_same_opening_allocation_can_have_distinct_native_continuations():
    receipt = dict(context_id='c',selected=['life'],household_stock_percent=60,
                   reference_root='keep_then_80',acceptable_allocations=dict(
                       context_id='c',selected=['life'],candidates=[]))
    for name in ('keep_then_60','keep_then_80'):
        receipt['acceptable_allocations']['candidates'].append(dict(
            label=name,household_stock_percent=60,feasible=True,
            policy=dict(context_id='c',selected=['life'],root_label=name,status='complete'),
            target=dict(context_id='c',selected=['life'],weights=dict(US=.6,Bonds=.4))))
    calls=[]
    def prepare(weights):
        calls.append(weights)
        return weights
    inputs,reference,excluded=joint.allocation_inputs(receipt,prepare)
    assert reference=='keep_then_80' and set(inputs)=={'keep_then_60','keep_then_80'}
    assert inputs['keep_then_60']==inputs['keep_then_80'] and excluded==[]
    assert inputs['keep_then_60'] is inputs['keep_then_80'] and len(calls)==1
    ambiguous=deepcopy(receipt);ambiguous.pop('reference_root')
    with pytest.raises(ValueError,match='one declared reference'):
        joint.allocation_inputs(ambiguous,lambda weights:weights)
    for ref in ('missing',None):
        changed=deepcopy(receipt);changed['reference_root']=ref
        with pytest.raises(ValueError,match='one declared reference'):
            joint.allocation_inputs(changed,lambda weights:weights)
    changed=deepcopy(receipt);changed['household_stock_percent']=80
    with pytest.raises(ValueError,match='saved opening allocation'):
        joint.allocation_inputs(changed,lambda weights:weights)


def test_same_input_object_reuses_exact_opening_actions_without_merging_policies(monkeypatch):
    inputs,_=setup(monkeypatch)
    inputs['later_80']=inputs['60']
    original=joint.household_search.build_candidates
    calls=[]
    def counted(value):
        calls.append(value)
        return original(value)
    monkeypatch.setattr(joint.household_search,'build_candidates',counted)
    plans,orders,envelope=call(inputs)
    assert len(calls)==2 and {id(value) for value in calls}=={id(v) for v in inputs.values()}
    second=envelope['families']['later_80']['candidate_ids']['baseline']
    assert plans[second] is plans['baseline'] and orders[second] is orders['baseline']
    assert envelope['arm_roots'][second]=='later_80' and envelope['arm_roots']['baseline']=='60'
    assert envelope['families']['later_80']['target_weights']==envelope['families']['60']['target_weights']


def test_policy_search_binds_baseline_only_challengers_and_refines_the_selected_policy(monkeypatch):
    inputs, generated = setup(monkeypatch)
    inputs['later_80'] = inputs['60']
    declaration = dict(schema_version=1, neighborhood='all_single_fork_grid_moves',
        reference_root='60', opening_baskets='reference_family_and_challenger_baselines',
        refinement_rounds=1, refinement_candidates=4, global_optimum_claim=False)
    built = []
    original = joint.household_search.build_candidates
    def build(value, **options):
        built.append((value, options))
        return original(value, **options)
    monkeypatch.setattr(joint.household_search, 'build_candidates', build)
    plans, orders, envelope = joint.build(inputs, '60', account='broker', as_of='2026-10-07',
        context_id='context', book_sha256='book', policy_search=declaration)
    assert len(plans) == 4  # Two baskets at the reference root and one at each alternative root.
    assert set(envelope['families']['60']['candidate_ids']) == {'allocation_only', 'baseline'}
    for root in ('80', 'later_80'):
        family = envelope['families'][root]
        assert set(family['candidate_ids']) == {'baseline'}
        assert len(family['mandate']['allocation_tolerances']) == len(family['proposals']['candidates']) == 1
    center = envelope['families']['later_80']['candidate_ids']['baseline']
    assert plans[center] is plans['baseline'] and orders[center] is orders['baseline']
    assert set(generated) == {id(inputs['60']),id(inputs['80'])}
    assert built == [(inputs['60'], {}), (inputs['80'], {'baseline_only':True})]
    assert envelope['policy_search'] == declaration
    envelope['proposal_id'] = 'prepared'
    plans[center] = plans['baseline'] = SimpleNamespace(allocation_tolerance=dict(US=1))
    calls = []
    def neighbors(value, local_plans, local_orders, proposals, request, source, **options):
        calls.append(options)
        assert set(local_plans) == {'baseline'}
        assert options['mandate']['allocation_anchor'] == envelope['families']['later_80']['mandate']['allocation_anchor']
        local_plans['lot_refine_1_us_basis'] = SimpleNamespace(allocation_tolerance=dict(US=1))
        local_orders['lot_refine_1_us_basis'] = local_orders[source]
        proposals['candidates'].append(dict(id='lot_refine_1_us_basis'))
        return True
    monkeypatch.setattr(joint.household_search, 'add_lot_neighbors', neighbors)
    monkeypatch.setattr(joint.household_search, 'make_mandate', lambda *a: pytest.fail('Rebuilt retained mandate'))
    _, _, result = joint.refine(inputs, plans, orders, envelope, center)
    assert calls[0]['limit'] == 4
    assert result['arm_roots']['joint_lot_refine_1_us_basis'] == 'later_80'
    assert result['families']['60'] == envelope['families']['60']
    assert result['policy_search'] == declaration
