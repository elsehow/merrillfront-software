from copy import deepcopy
import pytest

from . import joint, native_refinement
from .identity import digest
from .test_joint import fixture


def example():
    handoffs, request, roots = fixture()
    inputs = joint.bind(handoffs, request, roots, 'baseline')
    families = {}
    for root, candidate in [('60','baseline'),('80','alternate')]:
        families[root] = dict(candidate_ids=dict(reference=candidate), target_weights=dict(US=float(root)/100),
            mandate=dict(cash_minimum_usd=2000, allocation_tolerances={candidate:{}}),
            proposals=dict(candidates=[dict(id=candidate)], excluded=[]))
    original = dict(context_id='context', opening_request=deepcopy(request), arm_roots=deepcopy(roots), families=families)
    original['proposal_id'] = digest(original)
    inputs['broker_proposals'] = original
    inputs.pop('inputs_id'); inputs['inputs_id'] = digest(inputs)
    extended = deepcopy(original)
    extended['opening_request']['candidates'].append(dict(request['candidates'][1], id='refined'))
    extended['arm_roots']['refined'] = '80'
    family = extended['families']['80']
    family['candidate_ids']['lot_refine'] = 'refined'
    family['mandate']['allocation_tolerances']['refined'] = {}
    family['proposals']['candidates'].append(dict(id='refined'))
    extended['refinement'] = dict(parent_proposal_id=original['proposal_id'], source_id='alternate', rounds=1,
        limit=4, new_candidates=['refined'])
    extended.pop('proposal_id'); extended['proposal_id'] = digest(extended)
    return inputs, extended


def test_extension_only_adds_baskets_with_the_native_centers_existing_policy():
    inputs, broker = example(); original = deepcopy(inputs)
    result = native_refinement.extend(inputs, broker, 'alternate')
    assert inputs == original
    assert result['request'] == broker['opening_request']
    assert result['inputs_id'] != inputs['inputs_id']
    for before, after in zip(inputs['jobs'], result['jobs']):
        a, b = before['conditional_policies']['policies'], after['conditional_policies']['policies']
        assert b[:-1] == a
        assert b[-1] == dict(id='refined', params=next(p['params'] for p in a if p['id']=='alternate'))
    with pytest.raises(ValueError, match='one round'):
        native_refinement.extend(result, broker, 'refined')


@pytest.mark.parametrize('change', [
    lambda b: b['opening_request']['candidates'][0].update(fees_usd=50),
    lambda b: b['opening_request']['lots'][0].update(basis_usd=99),
    lambda b: b['arm_roots'].update(refined='60'),
    lambda b: b['families']['80']['mandate'].update(cash_minimum_usd=0),
    lambda b: b['families']['80']['mandate']['allocation_tolerances']['alternate'].update(US=1000),
    lambda b: b['families']['80']['proposals']['candidates'][0].update(value='changed'),
    lambda b: b['families']['60'].update(target_weights={'US':1}),
    lambda b: b['refinement'].update(source_id='baseline'),
    lambda b: b['families']['80']['candidate_ids'].update(reference='refined'),
])
def test_even_resealed_refinement_cannot_change_existing_facts_or_policies(change):
    inputs, broker = example()
    change(broker); broker.pop('proposal_id'); broker['proposal_id'] = digest(broker)
    with pytest.raises(ValueError): native_refinement.extend(inputs, broker, 'alternate')
