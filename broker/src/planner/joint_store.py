"""Retain finalized broker objects for native selection; never solve on restore.

Private artifacts live beside Merrillfront's ignored planning cache. Strict JSON
preserves Decimal order limits, lot quantities and tax review data across process
restarts. Storage and review confer no recommendation or execution authority.
"""
from dataclasses import asdict, fields, replace
from decimal import Decimal
import hashlib
import json
import fcntl
from pathlib import Path

from . import household_scoring
from .merrillfront_trades import module
from .optimizer.trade_plan import TradePlan, SellAction, BuyAction
from .optimizer.types import BuyOrder
from .plan_review import review_plan


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def _software_paths():
    # Both source checkouts and installed releases import this package.
    paths = list(Path(__file__).resolve().parent.rglob('*.py'))
    from .merrillfront_tax import binary_path
    tax_binary=binary_path()
    from .optimizer.native import binaries
    for binary in (tax_binary, *binaries()):
        if binary.is_file():
            paths.append(binary)
    return paths


def sources(extra_files=()):
    return {str(Path(p).resolve()): sha(p) for p in (*_software_paths(), *extra_files)}


def _sources_match(expected):
    # Old installations can still exist and pass their own hashes after a switch.
    return (bool(expected)
            and all(str(p.resolve()) in expected for p in _software_paths())
            and all(sha(p) == digest for p, digest in expected.items()))


def decimal_json(value):
    if isinstance(value,Decimal) and value.is_finite():
        return {'$decimal':str(value)}
    raise TypeError('Unsupported or nonfinite broker artifact value')


def restore_decimal(value):
    if '$decimal' not in value: return value
    if set(value)!={'$decimal'} or not isinstance(value['$decimal'],str):
        raise ValueError('Invalid decimal in broker artifact')
    result=Decimal(value['$decimal'])
    if not result.is_finite(): raise ValueError('Nonfinite decimal in broker artifact')
    return result


def construct(kind, value):
    if not isinstance(value,dict) or set(value)!={f.name for f in fields(kind)}:
        raise ValueError('Unsupported broker object schema')
    value=dict(value)
    if kind is TradePlan:
        value['deferred_for_lt']=tuple(tuple(v) for v in value.get('deferred_for_lt',()))
        value['sells']=tuple(construct(SellAction,v) for v in value['sells'])
        value['buys']=tuple(construct(BuyAction,v) for v in value['buys'])
        value['planning_warnings']=tuple(value['planning_warnings'])
    elif kind in (SellAction,BuyAction):
        value['exposure']=tuple(tuple(v) for v in value['exposure'])
    return kind(**value)


def validate_orders(plan, orders, inputs, mandate):
    """Use existing execution constraints and require the exact retained orders."""
    from .optimizer.composition import configured_policy, validate_review
    from .optimizer.types import search_passed
    from .optimizer.verify import household_requirements, verify_retained_plan

    validate_review(plan, inputs.portfolio, orders, policy=configured_policy(inputs.config))
    if not search_passed(plan.solver_status, getattr(plan, "diagnostics", None)) or plan.household_recommendation_id:
        raise ValueError('Retain an optimal proposal without publication authority')
    verify_retained_plan(plan, orders, inputs,
                         household=household_requirements(mandate.get('allocation_anchor'), mandate))


def retain(plan_path, envelope, plans, orders, inputs, revision, source_files):
    shared=module('allocation')
    body={k:v for k,v in envelope.items() if k!='proposal_id'}
    if (shared.digest(body)!=envelope.get('proposal_id') or not envelope.get('selection_id')
            or set(plans)!=set(orders) or set(plans)!={c['id'] for c in envelope['opening_request']['candidates']}):
        raise ValueError('Prepared broker identities or objects changed')
    for label,plan in plans.items():
        root=envelope['arm_roots'][label]
        value=inputs[root]
        validate_orders(plan,orders[label],value,envelope['families'][root]['mandate'])
        request=household_scoring.make_request(value.portfolio,value.joint_tax,{label:plan},
            envelope['opening_request']['account'],envelope['opening_request']['as_of'],envelope['context_id'],
            orders_by_plan=orders)
        expected={**envelope['opening_request'],'candidates':[next(c for c in envelope['opening_request']['candidates'] if c['id']==label)]}
        if request!=expected: raise ValueError('Retained orders differ from native opening inputs')
    artifact=dict(schema_version=1,kind='retained_joint_broker_proposals',envelope=envelope,
        revision=list(revision),source_files=source_files,
        plans={k:asdict(v) for k,v in plans.items()},orders={k:[asdict(o) for o in v] for k,v in orders.items()})
    encoded=json.loads(json.dumps(artifact,default=decimal_json,allow_nan=False))
    identity=shared.digest(encoded)
    directory=shared.root(plan_path)/'broker-proposals'
    directory.mkdir(parents=True,exist_ok=True)
    path=directory/(identity+'.json')
    # Indexing a preparation is not publication; the shared recommendation pointer
    # is the only authority for a selected basket.
    index=directory/(envelope['proposal_id']+'.index.json')
    pointer=dict(artifact=identity)
    with (directory/'write.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        if path.exists() and json.loads(path.read_text())!=encoded:
            raise ValueError('Immutable broker artifact changed')
        if index.exists() and json.loads(index.read_text())!=pointer:
            raise ValueError('A proposal cannot replace its retained executable orders')
        if not _sources_match(source_files):
            raise ValueError('Broker sources changed during retention')
        if not path.exists(): shared.atomic(path,encoded)
        if not index.exists(): shared.atomic(index,pointer)
    return dict(path=str(path.resolve()),sha256=sha(path),identity=identity)


def load(plan_path, proposal_id, revision):
    try:
        return _load(plan_path,proposal_id,revision)
    except (OSError,KeyError,TypeError,ArithmeticError) as error:
        raise ValueError('Retained broker proposals are missing or invalid; prepare current inputs again') from error


def _load(plan_path, proposal_id, revision):
    if not isinstance(proposal_id,str) or len(proposal_id)!=64 or any(c not in '0123456789abcdef' for c in proposal_id):
        raise ValueError('Invalid broker proposal identity')
    shared=module('allocation');directory=shared.root(plan_path)/'broker-proposals'
    index=json.loads((directory/(proposal_id+'.index.json')).read_text())
    identity=index['artifact']
    if not isinstance(identity,str) or len(identity)!=64 or any(c not in '0123456789abcdef' for c in identity):
        raise ValueError('Invalid broker artifact identity')
    path=directory/(identity+'.json');raw=path.read_text();encoded=json.loads(raw)
    envelope = encoded['envelope']
    if (shared.digest(encoded)!=identity or encoded.get('schema_version')!=1
            or encoded.get('kind')!='retained_joint_broker_proposals'
            or envelope['proposal_id']!=proposal_id or encoded['revision']!=list(revision)
            or shared.digest({k: v for k, v in envelope.items() if k != 'proposal_id'})!=proposal_id
            or set(encoded['plans'])!=set(encoded['orders'])
            or set(encoded['plans'])!={c['id'] for c in envelope['opening_request']['candidates']}
            or not _sources_match(encoded['source_files'])):
        raise ValueError('Broker inputs or retained objects changed')
    value=json.loads(raw,object_hook=restore_decimal)
    plans={k:construct(TradePlan,v) for k,v in value['plans'].items()}
    orders={k:[construct(BuyOrder,v) for v in values] for k,values in value['orders'].items()}
    return value,plans,orders,dict(path=str(path.resolve()),sha256=sha(path),identity=identity)


def review(plan_path, proposal_id, candidate_id, inputs, snapshot, selection_id, revision):
    artifact,plans,orders,identity=load(plan_path,proposal_id,revision)
    envelope=artifact['envelope']
    if (envelope['broker_book_sha256']!=snapshot['book_sha256']
            or envelope['selection_id']!=selection_id or candidate_id not in plans):
        raise ValueError('Broker snapshot, selection or chosen basket changed')
    root=envelope['arm_roots'][candidate_id];family=envelope['families'][root]
    if {k:float(v) for k,v in inputs.target_allocation.items()}!=family['target_weights']:
        raise ValueError('Chosen allocation differs from retained broker target')
    plan=plans[candidate_id];buys=orders[candidate_id]
    validate_orders(plan,buys,inputs,family['mandate'])
    request=household_scoring.make_request(inputs.portfolio,inputs.joint_tax,{candidate_id:plan},
        envelope['opening_request']['account'],snapshot['as_of'],envelope['context_id'],
        orders_by_plan={candidate_id:buys})
    candidate=next(c for c in envelope['opening_request']['candidates'] if c['id']==candidate_id)
    if request!={**envelope['opening_request'],'candidates':[candidate]}:
        raise ValueError('Current native tax facts or orders differ from retained inputs')
    plan=replace(plan,source_revision=envelope['context_id'])
    receipt=dict(kind='joint_broker_review',context_id=envelope['context_id'],proposal_id=proposal_id,
        selection_id=selection_id,broker_book_sha256=snapshot['book_sha256'],candidate=candidate,
        target_weights=family['target_weights'],artifact=identity,source_files=artifact['source_files'],
        review=review_plan(plan,inputs.portfolio,buys),execution_authority=False,
        cash_after_usd=plan.post_trade_allocation.get('Cash',0),
        sells=[dict(symbol=s.symbol,quantity=s.quantity,lot=s.lot_idx,value_usd=s.market_value,gain_usd=s.pnl) for s in plan.sells],
        buys=[dict(symbol=o.symbol,quantity=o.shares,price_usd=float(o.price)) for o in buys])
    return plan,buys,receipt
