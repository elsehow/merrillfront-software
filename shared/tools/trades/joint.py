"""Bind selected-life Plan exports to exact brokerage proposals.

Preparation only: no worlds, ranking, publication or order authority. Each
personal life keeps a separate native job. The native policy-set validator owns
policy compatibility; this transport binds the context, membership and sources.
"""
from copy import deepcopy
import json

from . import allocation, native_market
from tools import broker


def prepare_current(plan, context):
    """One local preparation call, using the saved selection on both sides."""
    receipt = allocation.proposal_target(plan, context['snapshot'], mode='policy_neighborhood')
    if receipt['context_id'] != context['id']:
        raise ValueError('The saved selection differs from the current Plan context')
    command = {k: receipt[k] for k in ('context_id', 'allocation_id')}
    command['proposal_mode'] = receipt['proposal_mode']
    try:
        proposals = broker.request('/api/optimizer/joint-proposals', command, timeout=1800)
    except Exception as error:
        raise ValueError('The broker could not prepare current joint proposals') from error
    return prepare_proposals(plan, context, receipt, proposals)


def refine_current(inputs, center):
    """Materialize the native exploratory center using retained broker objects."""
    command = dict(proposal_id=inputs['broker_proposals']['proposal_id'], source_id=center)
    try:
        result = broker.request('/api/optimizer/joint-refine', command, timeout=1800)
    except Exception as error:
        raise ValueError('The broker could not refine the current joint proposals') from error
    if result.get('added') is False and result.get('proposal_id') == command['proposal_id']:
        return None
    if result.get('added') is True:
        return result['proposals']
    raise ValueError('Broker refinement did not bind the requested proposal set')


def review_current(context_id, selection_id, proposal_id, candidate_id):
    """Recheck the retained broker objects; never regenerate a winning basket."""
    command=dict(context_id=context_id,selection_id=selection_id,proposal_id=proposal_id,candidate_id=candidate_id)
    try:
        return broker.request('/api/optimizer/joint-review', command, timeout=180)
    except Exception as error:
        raise ValueError('The exact broker basket could not be reviewed against current inputs') from error


def prepare_proposals(plan, context, receipt, proposals):
    if receipt['context_id'] != context['id']:
        raise ValueError('The saved selection differs from the current Plan context')
    body = {k: v for k, v in proposals.items() if k != 'proposal_id'}
    if (allocation.digest(body) != proposals.get('proposal_id')
            or proposals.get('kind') != 'joint_broker_proposals'
            or proposals.get('schema_version') != 1
            or proposals.get('recommendation_eligible') is not False
            or proposals.get('execution_authority') is not False):
        raise ValueError('Unsupported or changed broker proposal envelope')
    for key in ('context_id', 'allocation_id', 'selected', 'selection_id'):
        if proposals.get(key) != receipt[key]:
            raise ValueError('Broker proposals differ from the saved Plan selection')
    if any(proposals.get(k) != receipt.get(k) for k in ('proposal_mode', 'policy_search')):
        raise ValueError('Broker proposals changed the declared policy search')
    expected = {c['label']: c for c in receipt['acceptable_allocations']['candidates']}
    roots = set(proposals['arm_roots'].values())
    if set(proposals['families']) != roots or not roots <= set(expected):
        raise ValueError('Broker proposals contain undeclared allocation roots')
    reference = proposals['arm_roots'].get(proposals['reference'])
    if (reference not in expected or expected[reference]['household_stock_percent']
            != receipt['household_stock_percent']
            or ('reference_root' in receipt and reference != receipt['reference_root'])):
        raise ValueError('The broker substituted a different reference allocation')
    for root in roots:
        candidate = expected[root]
        if (not candidate['feasible'] or candidate['policy']['status'] != 'complete'
                or proposals['families'][root]['target_weights'] != candidate['target']['weights']):
            raise ValueError('Broker target differs from the complete Plan policy')
    result = prepare(plan, context, receipt['selected'], proposals['opening_request'],
                     proposals['arm_roots'], proposals['reference'], proposals['broker_book_sha256'],
                     policies={root: expected[root]['policy'] for root in roots})
    current = allocation.proposal_target(plan, context['snapshot'], mode=receipt.get('proposal_mode', 'selected'))
    if any(current[key] != receipt[key] for key in ('allocation_id','selection_id')):
        raise ValueError('The personal-life selection changed during preparation')
    result['broker_proposals'] = deepcopy(proposals)
    result['selection_id'] = receipt['selection_id']
    result.pop('inputs_id')
    result['inputs_id'] = allocation.digest(result)
    return result


def bind(handoffs, request, arm_roots, reference):
    candidates = request.get('candidates', [])
    ids = [c['id'] for c in candidates]
    if (not ids or len(set(ids)) != len(ids) or 'hold' in ids
            or reference not in ids or set(arm_roots) != {'hold', *ids}):
        raise ValueError('Every exact basket and hold need one declared allocation root')
    if any(c.get('cash_topup_usd', 0) != 0 for c in candidates):
        raise ValueError('Joint executable proposals cannot contain artificial cash probes')
    if arm_roots['hold'] != arm_roots[reference]:
        raise ValueError('Hold and the reference must share their continuation policy')
    if set(handoffs) != set(arm_roots.values()):
        raise ValueError('Native handoffs must cover exactly the declared allocation roots')
    context = None
    selected = None
    bundle = None
    market = None
    market_seen = False
    by_root = {}
    for root, handoff in handoffs.items():
        body = {k: v for k, v in handoff.items() if k != 'handoff_id'}
        if (allocation.digest(body) != handoff.get('handoff_id')
                or handoff.get('kind') != 'selected_native_policy_inputs'
                or handoff.get('schema_version') != 1
                or handoff.get('recommendation_eligible') is not False):
            raise ValueError('Changed or unsupported selected-life native handoff')
        policy = handoff['policy']
        policy_body = {k: v for k, v in policy.items() if k != 'policy_id'}
        if (allocation.digest(policy_body) != policy.get('policy_id')
                or policy.get('status') != 'complete' or policy.get('missing')
                or policy.get('root_label') != root
                or policy.get('context_id') != handoff['context_id']):
            raise ValueError('Incomplete or mismatched conditional policy handoff')
        lives = policy['selected']
        if not lives or lives != sorted(set(lives)) or set(policy['chains']) != set(lives):
            raise ValueError('Each selected personal life must have its own complete chain')
        if context is None:
            context, selected = handoff['context_id'], lives
        if (handoff['context_id'], lives) != (context, selected):
            raise ValueError('Allocation roots must share the same context and selected lives')
        exports = handoff['exports']
        if len(exports) != len(lives):
            raise ValueError('Missing or duplicated selected-life native export')
        policies = {}
        for exported in exports:
            if (exported.get('schema_version') != 1
                    or exported.get('kind') != 'conditional_native_policy_inputs'
                    or exported.get('recommendation_eligible') is not False
                    or exported.get('as_of') != request['as_of']
                    or len(exported.get('policies', [])) != 1):
                raise ValueError('Native export differs from the opening snapshot or selected life')
            declared = native_market.exported(exported)
            if market_seen and declared != market:
                raise ValueError('All allocation roots must use one native market receipt')
            market, market_seen = deepcopy(declared), True
            if bundle is None:
                bundle = exported.get('bundle_sha256')
            if not bundle or exported.get('bundle_sha256') != bundle:
                raise ValueError('All allocation roots must use one prepared household bundle')
            native = exported['policies'][0]
            life = native['life']
            if life not in lives or life in policies or native.get('strategy') != 'conditional-plan':
                raise ValueError('Missing or duplicated selected-life native policy')
            source = native['params'].get('own_source', {})
            if source != dict(path=native['plan'], fingerprint=native['plan_fingerprint']):
                raise ValueError('Native policy must bind its own staged life source')
            policies[life] = native
        by_root[root] = policies
    if request.get('source_revision') != context:
        raise ValueError('Opening proposals must bind the current Plan/broker context')
    jobs = []
    for life in selected:
        baseline = by_root[arm_roots[reference]][life]
        policies = []
        for arm in ['hold', *ids]:
            native = by_root[arm_roots[arm]][life]
            if (native['plan'], native['plan_fingerprint']) != (baseline['plan'], baseline['plan_fingerprint']):
                raise ValueError('Allocation alternatives cannot substitute a different personal life')
            policies.append(dict(id=arm, params=deepcopy(native['params'])))
        jobs.append(dict(life=life, plan=baseline['plan'], plan_fingerprint=baseline['plan_fingerprint'],
            trial=dict(strategy='conditional-plan', params=deepcopy(baseline['params'])),
            conditional_policies=dict(schema_version=1, policies=policies)))
        if market is not None:
            jobs[-1]['market_inputs'] = deepcopy(market)
    result = dict(schema_version=1, kind='selected_life_joint_inputs', context_id=context,
        selected=list(selected), bundle_sha256=bundle, reference=reference,
        request=deepcopy(request), arm_roots=deepcopy(arm_roots), jobs=jobs,
        handoff_ids={root: h['handoff_id'] for root, h in sorted(handoffs.items())},
        policy_roots={root: deepcopy(h['policy']) for root, h in sorted(handoffs.items())},
        personal_life_probabilities=None, recommendation_eligible=False, execution_authority=False)
    if market is not None:
        result['market_inputs'] = deepcopy(market)
    result['inputs_id'] = allocation.digest(result)
    return result


def prepare(plan, context, selected, request, arm_roots, reference, book_sha256, *, policies=None):
    """Export declared policies, without reconstructing choices from preview bands.

    Broker preparation supplies the policies bound to its allocation receipt.
    A direct preparation call reads the saved receipt first. Neither path can
    silently replace an evaluated continuation with the old preview's choice.
    """
    snapshot = context['snapshot']
    if (book_sha256 != snapshot['book_sha256']
            or request.get('as_of') != snapshot['as_of']
            or request.get('account') != snapshot['valuation']['account']):
        raise ValueError('Opening proposals differ from the current brokerage snapshot')
    roots = set(arm_roots.values())
    if policies is None:
        saved = allocation.active_target(plan, snapshot)
        if saved['context_id'] != context['id'] or saved['selected'] != sorted(selected):
            raise ValueError('Declared policies differ from the current selected personal lives')
        policies = {c['label']: c['policy'] for c in saved['acceptable_allocations']['candidates']
                    if c['label'] in roots}
    if (set(policies) != roots or not selected or len(set(selected)) != len(selected)
            or any(p.get('root_label') != root or p.get('context_id') != context['id']
                   or p.get('selected') != sorted(selected) for root, p in policies.items())):
        raise ValueError('Declared policies must cover exactly the requested roots and personal lives')
    handoffs = {}
    for root, policy in sorted(policies.items()):
        handoff = allocation.declared_native_policy(plan, context, deepcopy(policy))
        if handoff['policy'] != policy:
            raise ValueError('Native export changed the declared continuation policy')
        handoffs[root] = handoff
    result = bind(handoffs, request, arm_roots, reference)
    if result['selected'] != sorted(selected) or len(set(selected)) != len(selected):
        raise ValueError('Native handoffs differ from the requested personal lives')
    if allocation.context(plan)['id'] != context['id'] or result['context_id'] != context['id']:
        raise ValueError('Household or broker inputs changed during joint preparation')
    result['broker_book_sha256'] = book_sha256
    result.pop('inputs_id')
    result['inputs_id'] = allocation.digest(result)
    return result
