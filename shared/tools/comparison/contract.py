"""Versioned outcome interface, independent of a simulator or basket generator."""
from copy import deepcopy
import hashlib
import json
import math
import re

DETAILS = ('essential_periods', 'tax_periods')
BINDINGS = ('engine', 'household', 'worlds', 'scoring', 'accounting')
# The per-path record `finplan score --emit_path_outcomes` reports.
OUTCOMES = 'native_path_outcomes_v1'
MEASURES = ('essential_shortfall_usd', 'flexible_planned_usd', 'flexible_paid_usd')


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


def validate_outcome(p):
    """Shared native outcome/detail contract, usable without inventing two arms."""
    if type(p['world_id']) is not int or p['world_id']<0 or type(p['lifespan_months']) is not int or p['lifespan_months']<0:
        raise ValueError('invalid world or lifetime')
    for field in MEASURES:
        finite(p[field],field)
    finite(p['terminal_wealth_usd'],'terminal_wealth_usd',lower=-math.inf)
    if p['flexible_paid_usd']>p['flexible_planned_usd']+.01:
        raise ValueError('flexible spending paid exceeds its budget')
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
            if month in seen:
                raise ValueError('duplicate monthly aggregate')
            seen.add(month)
            keys={'essential_periods':('need_usd','shortfall_usd'),
                  'tax_periods':('paid_usd','refunded_usd','unpaid_balance_usd')}[name]
            for key in keys:finite(e[key],key)
            if name=='tax_periods':finite(e['assessed_usd'],'assessed_usd',lower=-math.inf)
            if name=='essential_periods' and e['shortfall_usd']>e['need_usd']:
                raise ValueError('essential shortfall exceeds need')
        # A non-null list asserts a complete aggregate export.
        if name=='essential_periods':
            if not math.isclose(math.fsum(e['shortfall_usd'] for e in entries),p['essential_shortfall_usd'],rel_tol=1e-10,abs_tol=.01):
                raise ValueError('essential periods do not reconcile')


def validate(packet):
    if packet.get('schema_version')!=2 or packet.get('kind')!='paired_plan_outcomes' or seal(packet)!=packet:
        raise ValueError('unsupported or changed outcome packet')
    accounting=packet['accounting']
    if accounting['numeraire']!='real_usd' or accounting.get('outcomes')!=OUTCOMES:
        raise ValueError('unsupported outcome definition')
    if not accounting.get('scope'):
        raise ValueError('explicit accounting scope required')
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
            validate_outcome(p)


def pair(packet,reference,candidate):
    validate(packet)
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
    return aa,bb
