"""Versioned outcome interface, independent of a simulator or basket generator."""
from copy import deepcopy
import hashlib
import json
import math
import re

DETAILS = ('goal_periods', 'essential_periods', 'spending_periods', 'tax_periods')
BINDINGS = ('engine', 'household', 'worlds', 'scoring', 'accounting')


def digest(value):
    return hashlib.sha256(json.dumps(value,sort_keys=True,separators=(',',':'),allow_nan=False).encode()).hexdigest()


def seal(packet):
    result=deepcopy(packet)
    result.pop('content_sha256',None)
    result['content_sha256']=digest(result)
    return result


def finite(value, label, lower=0):
    if type(value) not in (int,float) or not math.isfinite(value) or value<lower:
        raise ValueError('invalid '+label)


def vector(value, ids, label, maximum=None):
    if value is None:
        return
    if not isinstance(value,dict) or set(value)!=set(ids):
        raise ValueError('incomplete '+label)
    for x in value.values():
        finite(x,label)
        if maximum is not None and x>maximum:
            raise ValueError('out-of-range '+label)


def validate_outcome(p, ids, discount_rate):
    """Shared native outcome/detail contract, usable without inventing two arms."""
    if type(p['world_id']) is not int or p['world_id']<0 or type(p['lifespan_months']) is not int or p['lifespan_months']<0:
        raise ValueError('invalid world or lifetime')
    for field in ('spending_pv_usd','estate_pv_usd','essential_shortfall_usd'):
        if p[field] is not None:
            finite(p[field],field)
    vector(p['goal_scores'],ids,'goal scores',1)
    vector(p['goal_funded_usd'],ids,'goal funded dollars')
    if set(p['details'])!=set(DETAILS):
        raise ValueError('all optional details must be explicitly present or null')
    for name,entries in p['details'].items():
        if entries is None:
            continue
        if not isinstance(entries,list):
            raise ValueError('period details must be arrays or null')
        seen=set()
        for e in entries:
            month=e['month']
            if type(month) is not int or not 0<=month<=p['lifespan_months']:
                raise ValueError('invalid detail month')
            identity=(e.get('goal'),month)
            if identity in seen:
                raise ValueError('duplicate monthly aggregate')
            seen.add(identity)
            if name=='goal_periods':
                if e['goal'] not in ids:
                    raise ValueError('unknown period goal')
                for key in ('planned_usd','funded_usd','late_funded_usd'):
                    finite(e[key],key)
                if e['late_funded_usd']>e['funded_usd']:
                    raise ValueError('late funding exceeds funding')
            else:
                keys={'essential_periods':('need_usd','shortfall_usd'),
                      'spending_periods':('realized_usd',),
                      'tax_periods':('paid_usd','refunded_usd','unpaid_balance_usd')}[name]
                for key in keys:finite(e[key],key)
                if name=='tax_periods':finite(e['assessed_usd'],'assessed_usd',lower=-math.inf)
                if name=='essential_periods' and e['shortfall_usd']>e['need_usd']:
                    raise ValueError('essential shortfall exceeds need')
        # A non-null list asserts a complete aggregate export. Check
        # its totals where a corresponding scalar/vector is available.
        if name=='goal_periods' and p['goal_funded_usd'] is not None:
            for key in ids:
                total=math.fsum(e['funded_usd'] for e in entries if e['goal']==key)
                if not math.isclose(total,p['goal_funded_usd'][key],rel_tol=1e-10,abs_tol=.01):
                    raise ValueError('period funding does not reconcile with goal total')
        if name=='essential_periods' and p['essential_shortfall_usd'] is not None:
            if not math.isclose(math.fsum(e['shortfall_usd'] for e in entries),p['essential_shortfall_usd'],rel_tol=1e-10,abs_tol=.01):
                raise ValueError('essential periods do not reconcile')
        if name=='spending_periods' and p['spending_pv_usd'] is not None:
            pv=math.fsum(e['realized_usd']*math.exp(-discount_rate*e['month']/12) for e in entries)
            if not math.isclose(pv,p['spending_pv_usd'],rel_tol=1e-10,abs_tol=.01):
                raise ValueError('monthly spending does not reconcile with PV')


def validate(packet):
    if packet.get('schema_version')!=1 or packet.get('kind')!='paired_plan_outcomes' or seal(packet)!=packet:
        raise ValueError('unsupported or changed outcome packet')
    accounting=packet['accounting']
    if accounting['numeraire']!='real_usd' or accounting['resource_definition']!='discounted_consumption_gifts_plus_post_tax_estate_v1':
        raise ValueError('unsupported resource accounting definition')
    finite(accounting['discount_rate'],'discount rate')
    if not accounting.get('scope'):
        raise ValueError('explicit accounting scope required')
    goals=packet['goals']; ids=[g['id'] for g in goals]
    if not ids or len(set(ids))!=len(ids) or any(not isinstance(g,str) or not g for g in ids):
        raise ValueError('unique goal identities required')
    if any(not g.get('score_definition') or not g.get('label') for g in goals):
        raise ValueError('goal meaning and label required')
    if packet['sample_status'] not in ('previously_examined','fresh_fixed_design','synthetic'):
        raise ValueError('explicit sample status required')
    arms=packet['arms']
    if len(arms)<2 or len({a['id'] for a in arms})!=len(arms):
        raise ValueError('unique decision arms required')
    for arm in arms:
        if not arm.get('label') or not arm.get('id'):
            raise ValueError('decision identity and label required')
        for key in (*BINDINGS,'decision','source'):
            if not re.fullmatch('[0-9a-f]{64}',str(arm['provenance'].get(key,''))):
                raise ValueError('missing provenance: '+key)
        worlds=arm['outcomes']
        if len({p['world_id'] for p in worlds})!=len(worlds):
            raise ValueError('duplicate world')
        for p in worlds:
            validate_outcome(p,ids,accounting['discount_rate'])
    return ids


def pair(packet,reference,candidate):
    ids=validate(packet)
    arms={a['id']:a for a in packet['arms']}
    if reference==candidate or reference not in arms or candidate not in arms:
        raise ValueError('two distinct known decision arms required')
    a,b=arms[reference],arms[candidate]
    for key in BINDINGS:
        if a['provenance'][key]!=b['provenance'][key]:
            raise ValueError('incompatible provenance: '+key)
    aa=sorted(a['outcomes'],key=lambda p:p['world_id']);bb=sorted(b['outcomes'],key=lambda p:p['world_id'])
    if [p['world_id'] for p in aa]!=[p['world_id'] for p in bb]:
        raise ValueError('paired worlds differ')
    if [p['lifespan_months'] for p in aa]!=[p['lifespan_months'] for p in bb]:
        raise ValueError('paired lifecycle realizations differ')
    return aa,bb,ids
