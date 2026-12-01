"""Bind one broker-materialized lot neighborhood to existing native policies."""
from copy import deepcopy

from .identity import digest


def without(value, *keys):
    return {k:v for k,v in value.items() if k not in keys}


def retains(before, after):
    return all(after.get(k) == v for k,v in before.items())


def extend(inputs, broker, center):
    original = inputs['broker_proposals']
    if (original.get('refinement') is not None
            or broker.get('proposal_id') != digest(without(broker, 'proposal_id'))
            or without(broker, 'proposal_id', 'refinement', 'opening_request', 'arm_roots', 'families')
            != without(original, 'proposal_id', 'opening_request', 'arm_roots', 'families')):
        raise ValueError('Refinement changed broker facts or exceeded one round')
    before = inputs['request']; after = broker['opening_request']
    old = before['candidates']; new = after['candidates'][len(old):]
    if (after['candidates'][:len(old)] != old or not 1 <= len(new) <= 4
            or without(before, 'candidates') != without(after, 'candidates')
            or len({c['id'] for c in after['candidates']}) != len(after['candidates'])):
        raise ValueError('Refinement changed existing baskets or exceeded four new candidates')
    expected = dict(parent_proposal_id=original['proposal_id'], source_id=center, rounds=1, limit=4,
                    new_candidates=sorted(c['id'] for c in new))
    if broker.get('refinement') != expected or center not in {c['id'] for c in old}:
        raise ValueError('Refinement does not bind the declared native center')
    root = inputs['arm_roots'][center]
    if broker['arm_roots'] != {**inputs['arm_roots'], **{c['id']:root for c in new}}:
        raise ValueError('Lot refinement changed a continuation allocation')
    if set(broker['families']) != set(original['families']):
        raise ValueError('Refinement added a new allocation family')
    for label, family in original['families'].items():
        updated = broker['families'][label]
        if label != root:
            if updated != family: raise ValueError('Refinement changed another allocation family')
            continue
        if (without(updated, 'mandate', 'proposals', 'candidate_ids') != without(family, 'mandate', 'proposals', 'candidate_ids')
                or not retains(family['candidate_ids'], updated['candidate_ids'])
                or set(updated['candidate_ids'].values()) != set(family['candidate_ids'].values()) | {c['id'] for c in new}
                or len(set(updated['candidate_ids'].values())) != len(updated['candidate_ids'])
                or len(updated['candidate_ids']) > 16):
            raise ValueError('Refinement changed or exceeded its allocation family')
        m, n = family['mandate'], updated['mandate']
        if (without(m, 'allocation_tolerances') != without(n, 'allocation_tolerances')
                or not retains(m['allocation_tolerances'], n['allocation_tolerances'])
                or set(n['allocation_tolerances']) != set(updated['candidate_ids'].values())):
            raise ValueError('Refinement changed the original execution mandate')
        p, q = family['proposals'], updated['proposals']
        if (without(p, 'candidates', 'excluded') != without(q, 'candidates', 'excluded')
                or q['candidates'][:len(p['candidates'])] != p['candidates']
                or q['excluded'][:len(p['excluded'])] != p['excluded']
                or {c['id'] for c in q['candidates']} != set(updated['candidate_ids'].values())
                or len(q['candidates']) != len(updated['candidate_ids'])):
            raise ValueError('Refinement changed the original proposal manifest')
    result = deepcopy(inputs)
    result.update(request=deepcopy(after), broker_proposals=deepcopy(broker), arm_roots=deepcopy(broker['arm_roots']))
    for job in result['jobs']:
        policies = job['conditional_policies']['policies']
        source = next(p['params'] for p in policies if p['id'] == center)
        policies.extend(dict(id=c['id'], params=deepcopy(source)) for c in new)
    result.pop('inputs_id'); result['inputs_id'] = digest(result)
    return result
