"""Executable proposals across declared allocation roots; no welfare ranking.

The existing solver/finalizer owns brokerage feasibility. Merrillfront owns
conditional policies, simulation, comparison and eventual publication. Retain
the actual finalized plan/order objects so later selection cannot rebuild a
different basket under the winning label.
"""
from copy import deepcopy
from dataclasses import replace

from . import household_scoring, household_search
from .optimizer.errors import OptimizerError


def allocation_inputs(receipt, inputs_for_target):
    """Use only the saved Plan selection's complete, feasible policy roots."""
    from decimal import Decimal
    choices = receipt['acceptable_allocations']
    if (choices['context_id'] != receipt['context_id']
            or choices['selected'] != receipt['selected']):
        raise ValueError('The allocation choices differ from the saved Plan selection')
    labels = [c['label'] for c in choices['candidates']]
    if len(set(labels)) != len(labels):
        raise ValueError('Allocation roots must be distinct')
    # Distinct continuation policies may have the same opening allocation.
    # New native receipts identify the reference policy explicitly; older
    # receipts remain admissible only when their percentage is unambiguous.
    references = [c for c in choices['candidates']
                  if (c['label'] == receipt['reference_root'] if 'reference_root' in receipt
                      else c['household_stock_percent'] == receipt['household_stock_percent'])]
    if len(references) != 1:
        raise ValueError('The saved allocation must have one declared reference root')
    if references[0]['household_stock_percent'] != receipt['household_stock_percent']:
        raise ValueError('The reference policy differs from the saved opening allocation')
    reference = references[0]['label']
    inputs, excluded, targets = {}, [], {}
    for candidate in choices['candidates']:
        label = candidate['label']
        policy = candidate['policy']
        if (policy['context_id'] != receipt['context_id']
                or policy['selected'] != receipt['selected']
                or policy['root_label'] != label):
            raise ValueError('A conditional policy differs from its allocation context')
        if not candidate['feasible'] or policy['status'] != 'complete':
            if label == reference:
                raise ValueError('Complete the reference conditional policy before preparing trades')
            excluded.append(dict(root_label=label, reason=candidate.get('reason', 'continuation_not_evaluated')))
            continue
        target = candidate['target']
        if target['context_id'] != receipt['context_id'] or target['selected'] != receipt['selected']:
            raise ValueError('The executable target differs from its Plan context')
        weights = {k: Decimal(str(v)) for k, v in target['weights'].items()}
        key = tuple(sorted(weights.items()))
        if key not in targets:
            targets[key] = inputs_for_target(weights)
        inputs[label] = targets[key]
    return inputs, reference, excluded


def build(inputs_by_root, reference_root, *, account, as_of, context_id, book_sha256, policy_search=None):
    if not inputs_by_root or reference_root not in inputs_by_root:
        raise ValueError('A declared reference allocation and bounded target set are required')
    if policy_search is not None and policy_search != dict(schema_version=1,
            neighborhood='all_single_fork_grid_moves', reference_root=reference_root,
            opening_baskets='reference_family_and_challenger_baselines',
            refinement_rounds=1, refinement_candidates=4, global_optimum_claim=False):
        raise ValueError('Unsupported conditional policy search declaration')
    first = inputs_by_root[reference_root]
    if first.joint_tax is None:
        raise ValueError('Native tax bases are required for joint proposals')
    if any(inputs.portfolio is not first.portfolio or inputs.joint_tax is None
           for inputs in inputs_by_root.values()):
        raise ValueError('Joint proposals require one broker snapshot and native tax bases')
    plans, orders, roots, families, excluded = {}, {}, {}, {}, []
    opening = None
    candidates = []
    prepared = {}
    for index, root in enumerate(sorted(inputs_by_root)):
        inputs = inputs_by_root[root]
        try:
            # Only an identical input object can reuse finalized opening
            # actions. Equal percentages alone do not establish equal tax,
            # lot, quote or restriction inputs. Retain separate policy labels.
            if id(inputs) not in prepared:
                baseline_only = policy_search is not None and inputs is not first
                family_plans, family_orders, proposals = household_search.build_candidates(inputs,
                    **(dict(baseline_only=True) if baseline_only else {}))
                request = household_scoring.make_request(first.portfolio, inputs.joint_tax,
                    family_plans, account, as_of, context_id, orders_by_plan=family_orders)
                if not baseline_only and household_search.add_lot_neighbors(
                        inputs, family_plans, family_orders, proposals, request):
                    request = household_scoring.make_request(first.portfolio, inputs.joint_tax,
                        family_plans, account, as_of, context_id, orders_by_plan=family_orders)
                for label, plan in family_plans.items():
                    context = getattr(plan, 'verification_context', {})
                    if 'closing_search' in context:
                        context = {k: v for k, v in context.items() if k != 'closing_search'}
                        family_plans[label] = replace(plan, verification_context=context)
                mandate = household_search.make_mandate(inputs, family_plans)
                prepared[id(inputs)] = (family_plans, family_orders, proposals, request, mandate)
            family_plans, family_orders, proposals, request, mandate = prepared[id(inputs)]
        except (OptimizerError, ValueError) as error:
            if root == reference_root:
                raise ValueError('The reference allocation has no executable baseline') from error
            excluded.append(dict(root_label=root, reason=str(error)))
            continue
        if policy_search is not None and root != reference_root:
            # A declared coordinate search, not a policy/basket cross product.
            # Keep the identical finalized baseline under each future policy;
            # the native scout may then request its existing lot refinement.
            family_plans = {'baseline': family_plans['baseline']}
            family_orders = {'baseline': family_orders['baseline']}
            request = {**request, 'candidates': [c for c in request['candidates'] if c['id'] == 'baseline']}
            proposals = {**deepcopy(proposals),
                         'candidates': [deepcopy(c) for c in proposals['candidates'] if c['id'] == 'baseline']}
            mandate = {**deepcopy(mandate), 'allocation_tolerances': {
                'baseline': deepcopy(mandate['allocation_tolerances']['baseline'])}}
        facts = {k: v for k, v in request.items() if k != 'candidates'}
        if opening is None:
            opening = facts
        if facts != opening:
            raise ValueError('Allocation roots changed opening facts, quotes or native tax bases')
        rename = {label: ('baseline' if root == reference_root and label == 'baseline'
                          else f'root_{index}_{label}') for label in family_plans}
        if (set(family_orders) != set(family_plans)
                or {c['id'] for c in request['candidates']} != set(family_plans)):
            raise ValueError('Finalized plans, orders and native baskets differ')
        for candidate in request['candidates']:
            old = candidate['id']; label = rename[old]
            plans[label], orders[label], roots[label] = family_plans[old], family_orders[old], root
            candidates.append({**deepcopy(candidate), 'id': label})
        mandate = deepcopy(mandate)
        mandate['allocation_tolerances'] = {rename[k]: v for k, v in mandate['allocation_tolerances'].items()}
        proposals = deepcopy(proposals)
        for item in proposals['candidates']:
            item['id'] = rename[item['id']]
        for key in ('baseline_id',):
            if key in proposals: proposals[key] = rename[proposals[key]]
        families[root] = dict(mandate=mandate, proposals=proposals, candidate_ids=rename,
            target_weights={k: float(v) for k, v in inputs.target_allocation.items()})
    if 'baseline' not in plans:
        raise ValueError('Joint proposals cannot substitute a challenger for the executable baseline')
    roots['hold'] = reference_root
    envelope = dict(schema_version=1, kind='joint_broker_proposals', context_id=context_id,
        broker_book_sha256=book_sha256, opening_request={**opening, 'candidates': candidates},
        arm_roots=roots, reference='baseline', families=families, excluded_roots=excluded,
        recommendation_eligible=False, execution_authority=False)
    if policy_search is not None:
        envelope['policy_search'] = deepcopy(policy_search)
    return plans, orders, envelope


def refine(inputs_by_root, plans, orders, envelope, source_id):
    """One bounded lot neighborhood; preserve every already finalized basket."""
    if envelope.get('refinement') is not None or source_id not in plans:
        raise ValueError('Refinement requires an original declared candidate and one round only')
    root = envelope['arm_roots'][source_id]
    family = envelope['families'][root]
    names = family['candidate_ids']
    inverse = {label: local for local, label in names.items()}
    local_plans = {local: plans[label] for local, label in names.items()}
    local_orders = {local: orders[label] for local, label in names.items()}
    limit = min(4, 16-len(local_plans))
    if limit <= 0:
        return None
    inputs = inputs_by_root[root]
    if any(value.portfolio is not inputs.portfolio for value in inputs_by_root.values()):
        raise ValueError('Refinement changed the broker snapshot')
    facts = {k:v for k,v in envelope['opening_request'].items() if k != 'candidates'}
    request = {**deepcopy(facts), 'candidates':[{**deepcopy(c), 'id':inverse[c['id']]}
        for c in envelope['opening_request']['candidates'] if c['id'] in inverse]}
    proposals = deepcopy(family['proposals'])
    for candidate in proposals['candidates']:
        candidate['id'] = inverse[candidate['id']]
    proposals['baseline_id'] = 'baseline'
    retained_mandate = None
    if envelope.get('policy_search') is not None:
        retained_mandate = deepcopy(family['mandate'])
        retained_mandate['allocation_tolerances'] = {
            inverse[k]:v for k,v in retained_mandate['allocation_tolerances'].items()}
    added = household_search.add_lot_neighbors(inputs, local_plans, local_orders, proposals, request,
        inverse[source_id], refine=True, limit=limit,
        **(dict(mandate=retained_mandate) if retained_mandate is not None else {}))
    if not added:
        return None
    request = household_scoring.make_request(inputs.portfolio, inputs.joint_tax, local_plans,
        facts['account'], facts['as_of'], facts['source_revision'], orders_by_plan=local_orders)
    if {k:v for k,v in request.items() if k != 'candidates'} != facts:
        raise ValueError('Refinement changed opening facts or native tax bases')
    mandate = (household_search.make_mandate(inputs, local_plans) if retained_mandate is None
               else {**retained_mandate, 'allocation_tolerances': {
                   k:p.allocation_tolerance for k,p in local_plans.items()}})
    result, next_plans, next_orders = deepcopy(envelope), dict(plans), dict(orders)
    expanded = dict(names)
    new_ids = set(local_plans)-set(names)
    if not 1 <= len(new_ids) <= limit:
        raise ValueError('Refinement exceeded its declared neighborhood')
    original = {c['id']: c for c in envelope['opening_request']['candidates']}
    for candidate in request['candidates']:
        local = candidate['id']
        if local in names:
            if {**candidate, 'id':names[local]} != original[names[local]]:
                raise ValueError('Refinement changed an existing finalized basket')
            continue
        label = f'joint_{local}'
        if label in plans:
            raise ValueError('Refinement duplicated an existing candidate identity')
        expanded[local] = label
        next_plans[label], next_orders[label] = local_plans[local], local_orders[local]
        result['opening_request']['candidates'].append({**candidate, 'id':label})
        result['arm_roots'][label] = root
    for candidate in proposals['candidates']:
        candidate['id'] = expanded[candidate['id']]
    proposals['baseline_id'] = expanded['baseline']
    mandate['allocation_tolerances'] = {expanded[k]:v for k,v in mandate['allocation_tolerances'].items()}
    result['families'][root].update(candidate_ids=expanded, mandate=mandate, proposals=proposals)
    result['refinement'] = dict(parent_proposal_id=envelope['proposal_id'], source_id=source_id, rounds=1, limit=4,
                                new_candidates=sorted(expanded[key] for key in new_ids))
    result.pop('proposal_id')
    return next_plans, next_orders, result
