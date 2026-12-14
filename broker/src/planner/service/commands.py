"""Direct planning operations; path identifiers preserve the offline JSON protocol.

No listener, credentials loader or background work is started by this module.
"""
from __future__ import annotations
from dataclasses import dataclass, field
from decimal import Decimal
import json
from . import state


@dataclass
class Result:
    body: dict
    status: int = 200
    headers: dict = field(default_factory=lambda: {'Content-Type': 'application/json'})


def _wire(*args, **kwargs):
    """Normalize the existing protocol's Decimal numbers at its JSON boundary."""
    return json.loads(json.dumps(args[0] if args else kwargs, default=float, allow_nan=False))


def _parse_target_args(query) -> tuple[str, dict[str, Decimal], float]:
    """Parse the allocation for the single production plan.

    Targets are named blocks under `allocations` in config.yaml;
    `default_allocation` picks the one used when ?target= is absent.

    Returns (target_name, target, zero legacy bonus).
    """
    if float(query.get("simplification", 0)) != 0:
        raise ValueError("Simplification bonuses are retired; request the recommended plan without a bonus")
    target_name = query.get("target") or state.CONFIG.default_allocation or ""
    if state.CONFIG.default_allocation == 'merrillfront':
        if target_name != 'merrillfront':
            raise ValueError('The production target comes from Merrillfront Plan; named allocation overrides are disabled')
        from src.planner.plan_allocation import target, weights
        receipt=target(state._get_state().portfolio,state.CONFIG,state.MAPPING)
        if not receipt.get('allocation_id'):
            raise ValueError(receipt.get('reason') or 'A current shared household recommendation is required.')
        expected=query.get('allocation_id')
        if expected and expected!=receipt['allocation_id']:
            raise ValueError('The displayed allocation changed. Read the current allocation before continuing.')
        return 'merrillfront:'+receipt['allocation_id'], weights(receipt), 0.0
    return target_name, state.CONFIG.allocations.get(target_name, {}), 0.0

def api_allocation_snapshot():
    from src.planner.plan_allocation import snapshot
    return _wire(snapshot(state._get_state().portfolio,state.CONFIG,state.MAPPING))

def api_joint_proposals(command):
    """Prepare bounded exact baskets from saved Plan roots; no MC or selection."""
    from src.planner import joint_proposals, plan_allocation, joint_store
    from src.planner.merrillfront_trades import module

    if (not isinstance(command, dict) or set(command) not in (
            {'context_id', 'allocation_id'}, {'context_id', 'allocation_id', 'proposal_mode'})):
        raise ValueError('Joint preparation requires context, allocation IDs and an optional proposal mode')
    if state.CONFIG.default_allocation != 'merrillfront' or state.CONFIG.facts is None:
        raise ValueError('Joint preparation requires the shared Merrillfront Plan allocation')
    s = state._get_state()
    shared = module('allocation')
    plan = state.CONFIG.facts.plan_path
    snapshot = plan_allocation.snapshot(s.portfolio, state.CONFIG, state.MAPPING)
    mode = command.get('proposal_mode', 'selected')
    receipt = (shared.active_target(plan, snapshot) if mode == 'selected'
               else shared.proposal_target(plan, snapshot, mode=mode))
    if any(command[k] != receipt[k] for k in ('context_id', 'allocation_id')):
        raise ValueError('The displayed Plan allocation is stale; refresh before preparing trades')
    with state._optimizer_lock:
        inputs, reference, excluded = joint_proposals.allocation_inputs(
            receipt, lambda weights: state._optimizer_inputs(s, weights))
        plans, orders, envelope = joint_proposals.build(inputs, reference,
            account=state.CONFIG.facts.account, as_of=snapshot['as_of'],
            context_id=receipt['context_id'], book_sha256=snapshot['book_sha256'],
            **(dict(policy_search=receipt['policy_search']) if mode != 'selected' else {}))
        envelope['excluded_roots'] = excluded + envelope['excluded_roots']
        envelope.update(allocation_id=receipt['allocation_id'], selected=receipt['selected'],selection_id=receipt['selection_id'])
        if mode != 'selected':
            envelope['proposal_mode'] = mode
        # Re-read both the broker and saved personal-life selection. No self HTTP
        # call: native policy export is a separate coordinator operation.
        if state._state is not s or state._csv_mtimes() != s.csv_mtimes:
            raise ValueError('Broker inputs changed during joint preparation')
        current = plan_allocation.snapshot(s.portfolio, state.CONFIG, state.MAPPING)
        verified = (shared.active_target(plan, current) if mode == 'selected'
                    else shared.proposal_target(plan, current, mode=mode))
        if any(verified[key] != receipt[key] for key in ('allocation_id','selection_id')):
            raise ValueError('Plan or broker inputs changed during joint preparation')
        envelope['proposal_id'] = shared.digest(envelope)
        joint_store.retain(plan,envelope,plans,orders,inputs,s.csv_mtimes,joint_store.sources(state._input_files()))
        # Keep actual finalized objects for eventual receipt-bound publication.
        # This cache is not consulted by preview, order export or recommendation.
        _joint_preparation.clear()
        _joint_preparation[envelope['proposal_id']] = (s, plans, orders, envelope, inputs)
    return _wire(envelope)

def api_joint_refine(command):
    """Materialize one native-selected neighborhood; no scoring or publication."""
    from src.planner import joint_proposals, plan_allocation, joint_store
    from src.planner.merrillfront_trades import module
    if (not isinstance(command, dict) or set(command) != {'proposal_id', 'source_id'}
            or any(not isinstance(v, str) or not v for v in command.values())):
        raise ValueError('Refinement requires the prepared proposal and native center IDs')
    current_state = state._get_state()
    if state.CONFIG.facts is None:
        raise ValueError('A shared household plan is required')
    plan_path=state.CONFIG.facts.plan_path
    shared = module('allocation')
    with state._optimizer_lock:
        saved = _joint_preparation.get(command['proposal_id'])
        if saved is None:
            artifact,plans,orders,_=joint_store.load(plan_path,command['proposal_id'],current_state.csv_mtimes)
            envelope=artifact['envelope']
            inputs={root:state._optimizer_inputs(current_state,{k:Decimal(str(v)) for k,v in family['target_weights'].items()})
                    for root,family in envelope['families'].items()}
            saved=(current_state,plans,orders,envelope,inputs)
        s, plans, orders, envelope, inputs = saved
        def current():
            if s is not current_state or state._state is not s or state._csv_mtimes() != s.csv_mtimes:
                raise ValueError('Broker inputs changed during joint refinement')
            snapshot = plan_allocation.snapshot(s.portfolio, state.CONFIG, state.MAPPING)
            mode = envelope.get('proposal_mode', 'selected')
            receipt = (shared.active_target(plan_path, snapshot) if mode == 'selected'
                       else shared.proposal_target(plan_path, snapshot, mode=mode))
            if any(receipt[k] != envelope[k] for k in ('context_id', 'allocation_id', 'selected','selection_id')):
                raise ValueError('Plan selection changed during joint refinement')
        current()
        refined = joint_proposals.refine(inputs, plans, orders, envelope, command['source_id'])
        current()
        if refined is None:
            return _wire(added=False, proposal_id=envelope['proposal_id'])
        plans, orders, envelope = refined
        envelope['proposal_id'] = shared.digest(envelope)
        joint_store.retain(plan_path,envelope,plans,orders,inputs,s.csv_mtimes,
                           joint_store.sources(state._input_files()))
        _joint_preparation.clear()
        _joint_preparation[envelope['proposal_id']] = (s, plans, orders, envelope, inputs)
        return _wire(added=True, proposals=envelope)

def api_joint_review(command):
    """Review retained exact orders against live inputs; no solve or publication."""
    from src.planner import joint_store, plan_allocation
    from src.planner.merrillfront_trades import module
    if not isinstance(command,dict) or set(command)!={'proposal_id','candidate_id','context_id','selection_id'}:
        raise ValueError('Joint review requires the proposal, basket and current selection identities')
    if state.CONFIG.default_allocation!='merrillfront' or state.CONFIG.facts is None:
        raise ValueError('Joint review requires the shared household Plan')
    s=state._get_state();plan=state.CONFIG.facts.plan_path;shared=module('allocation')
    with state._optimizer_lock:
        snapshot=plan_allocation.snapshot(s.portfolio,state.CONFIG,state.MAPPING)
        artifact,_,_,_=joint_store.load(plan,command['proposal_id'],s.csv_mtimes)
        envelope=artifact['envelope']
        mode=envelope.get('proposal_mode','selected')
        receipt=(shared.active_target(plan,snapshot) if mode=='selected'
                 else shared.proposal_target(plan,snapshot,mode=mode))
        if any(command[k]!=receipt[k] for k in ('context_id','selection_id')):
            raise ValueError('The selected household Plan changed before broker review')
        envelope=artifact['envelope'];root=envelope['arm_roots'].get(command['candidate_id'])
        choices={c['label']:c for c in receipt['acceptable_allocations']['candidates']}
        if (root not in choices or not choices[root]['feasible'] or choices[root]['policy']['status']!='complete'
                or choices[root]['target']['weights']!=envelope['families'][root]['target_weights']):
            raise ValueError('The retained basket lacks a complete current Plan allocation')
        inputs=state._optimizer_inputs(s,{k:Decimal(str(v)) for k,v in envelope['families'][root]['target_weights'].items()})
        _,_,review=joint_store.review(plan,command['proposal_id'],command['candidate_id'],inputs,snapshot,
                                    receipt['selection_id'],s.csv_mtimes)
        if (state._state is not s or state._csv_mtimes()!=s.csv_mtimes
                or shared.active_target(plan,plan_allocation.snapshot(s.portfolio,state.CONFIG,state.MAPPING))['selection_id']!=receipt['selection_id']):
            raise ValueError('Household or broker inputs changed during review')
        return _wire(review)

def api_household_recommendation(query):
    """Read the same current native recommendation used by review and exports."""
    s = state._get_state()
    name, target, _ = _parse_target_args(query)
    if state.CONFIG.default_allocation=='merrillfront':
        from .joint import current
        with state._optimizer_lock:
            selected=current(s,name,target)
        return _wire(selected.household_result if selected is not None else dict(status='not_evaluated',recommendation=None))
    selected = state._household_selection.get(state._selection_key(s, name, target))
    if selected is None or selected.household_result is None:
        return _wire(status='not_evaluated', recommendation=None)
    state._check_household_selection(selected)
    return _wire(selected.household_result)

def _reviewed_opt(query):
    from src.planner.plan_review import review_plan
    s = state._get_state()
    name, target, simplification = _parse_target_args(query)
    if query.get('source') == 'household':
        # An explicit request for the retained household publication.
        with state._optimizer_lock:
            if state.CONFIG.default_allocation == 'merrillfront':
                from .joint import current
                opt = current(s, name, target)
            else:
                opt = state._household_selection.get(state._selection_key(s, name, target))
                if opt is not None:
                    state._check_household_selection(opt)
            if opt is None:
                raise ValueError('This household study has no current publication')
    else:
        opt = state._get_opt(s, name, target, simplification)
    review = review_plan(opt.plan, s.portfolio, opt.buy_orders)
    return s, opt, review

def api_plan_review(query):
    """Download the exact preview and lots, including blocked draft plans."""
    import json
    _, _, review = _reviewed_opt(query)
    if query.get('plan_id') != review['plan_id']:
        return _wire(error='Plan changed. Refresh the preview before downloading.'), 409
    return Result(json.loads(json.dumps(review, default=str)), headers={
        'Content-Type': 'application/json',
        'Content-Disposition': f'attachment; filename=plan-{review["plan_id"]}.json'})

_joint_preparation: dict[str, tuple[state.PortfolioState, dict, dict, dict, dict]] = {}


_OPERATIONS = {
    '/api/optimizer/allocation-snapshot': lambda command, query: api_allocation_snapshot(),
    '/api/optimizer/joint-proposals': lambda command, query: api_joint_proposals(command),
    '/api/optimizer/joint-refine': lambda command, query: api_joint_refine(command),
    '/api/optimizer/joint-review': lambda command, query: api_joint_review(command),
    '/api/optimizer/household-recommendation': lambda command, query: api_household_recommendation(query),
    '/api/plan/review': lambda command, query: api_plan_review(query),
}


def dispatch(path, command=None, query=None):
    """Run one operation, retaining the offline protocol's status/error receipts."""
    from src.planner.facts import FactsUnavailable
    from src.planner.optimizer.errors import PostconditionViolation, MissingSwapTargetError
    from src.planner.loader import ParseError
    if path not in _OPERATIONS:
        raise ValueError('Offline broker operation is not allowed')
    try:
        value = _OPERATIONS[path](command, query or {})
    except (FactsUnavailable, PostconditionViolation, MissingSwapTargetError, ParseError, ValueError) as error:
        return Result(dict(error=str(error), planning_available=False), 422)
    if isinstance(value, Result):
        return value
    if isinstance(value, tuple):
        return Result(value[0], value[1])
    return Result(value)
