"""Read-only conditional-plan export adapter. No simulation or trade authority.

The empty template comes from native --validate_only receipts. Completed rows
must reproduce those identities and the frozen study's entire world roster.
"""
from copy import deepcopy
import hashlib
import json
import math
import re
from pathlib import Path

from .contract import digest, seal, validate, pair
from .study import headers
from tools.experiments.goal_distributions import load_sample, sha256

SCOPE = 'conditional_native_discounted_consumption_services_plus_post_tax_estate'


def reference_refresh_inputs(receipt, original):
    """Verify native refresh transport; never construct or rescale a forecast."""
    refresh = receipt['decision'].get('reference_refresh')
    if refresh is None:
        return original
    if not isinstance(refresh, dict):
        raise ValueError('Invalid native reference refresh receipt')
    current = refresh.get('current_inputs', {})
    source = refresh.get('source', {})
    identity = lambda value: isinstance(value, str) and re.fullmatch('[0-9a-f]{64}', value)
    if (not isinstance(current, dict) or not isinstance(source, dict)
            or refresh.get('schema_version') != 1 or refresh.get('kind') != 'same_date_quote_reference_refresh'
            or type(refresh.get('reference_worlds_constructed_this_evaluation')) is not int
            or refresh['reference_worlds_constructed_this_evaluation'] != 0
            or refresh.get('scoring_futures_used') is not False
            or refresh.get('original_input_sha256') != receipt['decision']['accounted_reference']['input_sha256']
            or not identity(refresh.get('observation_sha256'))
            or not identity(refresh.get('current_input_sha256'))
            or not identity(source.get('sha256')) or not isinstance(source.get('path'), str)
            or not Path(source['path']).is_absolute()):
        raise ValueError('Invalid native reference refresh receipt')
    coordinates = refresh.get('coordinates', {})
    if (not isinstance(coordinates, dict) or coordinates.get('current_usd_per_original_usd') != 1
            or coordinates.get('original_month') is None
            or coordinates.get('original_month') != coordinates.get('current_month')):
        raise ValueError('Quote refresh cannot change reference dates or units')
    def unmarked(value):
        value = deepcopy(value)
        if (not isinstance(value, dict) or value.get('schema_version') != 2
                or not identity(value.get('adopted_household', {}).get('declared_inputs_sha256'))):
            raise ValueError('Reference lacks native quote-refresh inputs')
        try:
            value['adopted_household'].pop('inputs_sha256')
            value['marked_opening'].pop('source_revision')
            for lot in value['marked_opening']['lots']:
                lot.pop('value_usd')
        except (KeyError, TypeError, AttributeError) as error:
            raise ValueError('Incomplete native reference refresh inputs') from error
        return value
    if unmarked(current) != unmarked(original):
        raise ValueError('Native reference refresh changed its original contracts')
    return current


def reference_declaration(receipt):
    """Reference inputs are fixed at admission; no scoring seed enters them."""
    decision = receipt['decision']
    declaration = decision.get('accounted_reference')
    enabled = decision['params'].get('accounted_reference', False)
    if not enabled:
        if declaration is not None or receipt.get('accounted_reference') is not None or decision.get('reference_refresh') is not None:
            raise ValueError('unexpected accounted reference')
        return None
    if (not isinstance(declaration, dict)
            or not re.fullmatch('[0-9a-f]{64}', str(declaration.get('input_sha256', '')))
            or declaration.get('reference_worlds_generated') != 0
            or declaration.get('scoring_futures_used') is not False):
        raise ValueError('missing prebound accounted reference')
    inputs = reference_refresh_inputs(receipt, declaration.get('inputs', {}))
    if (inputs.get('engine') != receipt['engine']
            or inputs.get('adopted_household') != receipt['household']
            or inputs.get('accounting_and_execution') != receipt['binding']
            or inputs.get('tax_mode') != receipt['scoring'].get('tax_mode')
            or inputs.get('reference_scope') != 'adopted_opening_before_proposed_trades'
            or inputs.get('control_world', {}).get('kind') != 'native_accounted_deterministic_control_v1'):
        raise ValueError('reference inputs disagree with the native receipt')
    if inputs.get('policy') != decision['params']:
        raise ValueError('reference uses a different continuation policy')
    return declaration


def reference_completion(receipt):
    declaration = reference_declaration(receipt)
    completed = receipt.get('accounted_reference')
    if declaration is None:
        return None
    if not isinstance(completed, dict):
        raise ValueError('missing completed reference receipt')
    expected = dict(declaration, reference_worlds_generated=1)
    if any(completed.get(k) != v for k, v in expected.items()):
        raise ValueError('reference calculation differs from its prebound inputs')
    if (not re.fullmatch('[0-9a-f]{64}', str(completed.get('observation_sha256', '')))
            or type(completed.get('months')) is not int
            or completed['months'] != len(declaration['inputs']['policy']['own']['income'])):
        raise ValueError('incomplete accounted reference observations')
    refresh = receipt['decision'].get('reference_refresh')
    if refresh is not None and completed['observation_sha256'] != refresh['observation_sha256']:
        raise ValueError('Refreshed reference observations differ from the admitted original')
    return completed


def check_reference_completion(row, receipt):
    if row.get('accounted_reference') != reference_completion(receipt):
        raise ValueError('reference output and retained receipt differ')
    if row.get('reference_refresh') != receipt['decision'].get('reference_refresh'):
        raise ValueError('Reference refresh output and retained receipt differ')


def check_resource_accounting(resource, receipt):
    """A completed resource row must retain the prebound accounting model."""
    expected = receipt.get('binding', {}).get('investment_accounting')
    if resource.get('investment_accounting') != expected:
        raise ValueError('resource accounting differs from its native receipt')
    # Older offline receipts can omit this capability. Nominal policies cannot.
    params = receipt['decision']['params']
    if params.get('accounting') is not None and not isinstance(expected, dict):
        raise ValueError('bound nominal resource accounting is missing')


def seed_digest(worlds):
    return 'sha256:' + hashlib.sha256(b''.join(s.to_bytes(8, 'little') for s in worlds)).hexdigest()


def provenance(receipt, source):
    if receipt['decision']['strategy'] != 'conditional-plan':
        raise ValueError('conditional native accounting required')
    reference = reference_declaration(receipt)
    accounting = dict(binding=receipt['binding'],policy=receipt['decision']['strategy'],
        params=receipt['decision']['params'],retirement=receipt['decision'].get('retirement_continuation'),scope=SCOPE)
    if reference is not None:
        accounting['accounted_reference'] = reference
    if receipt['decision'].get('reference_refresh') is not None:
        accounting['reference_refresh'] = receipt['decision']['reference_refresh']
    return dict(engine=receipt['engine']['executable_sha256'],
        household=receipt['household']['inputs_sha256'],
        worlds=digest(dict(futures=receipt['futures'],worlds=receipt['compatibility']['worlds'])),
        scoring=digest(dict(scoring=receipt['scoring'],goals=receipt['compatibility']['goals'])),
        accounting=digest(accounting),
        decision=receipt['decision']['opening_trade']['intervention_sha256'],source=source)


def check_receipt(receipt, design):
    if receipt['decision']['strategy'] != 'conditional-plan':
        raise ValueError('conditional-plan receipt required')
    if receipt['futures']['seed_digest'] != seed_digest(design['world_ids']) or receipt['futures']['seed_count'] != len(design['world_ids']):
        raise ValueError('native receipt does not bind the frozen worlds')
    goals={g['id']:g['score_definition'] for g in design['goals']}
    if receipt['compatibility']['goals'] != goals:
        raise ValueError('native goal semantics differ from the frozen design')
    trade=receipt['decision']['opening_trade']
    if trade['request_sha256'] != digest(design['request']):
        raise ValueError('native request bytes must be the canonical frozen request')
    expected=next((c for c in design['request']['candidates'] if c['id']==trade['id']),None)
    if expected is None:
        raise ValueError('unexpected native comparison arm')
    # Native decoding fills omitted optional cash topups. Compare this single
    # documented default, preserving all quantities, lots, prices and fees.
    expected=deepcopy(expected); expected.setdefault('cash_topup_usd',0.0)
    if trade['candidate']!=expected:
        raise ValueError('native intervention differs from frozen basket')


def template(validation_rows, design, *, _check_receipt=check_receipt, _provenance=provenance):
    ids=[design['reference'],design['candidate']]
    selected={r['opening_trade']['id']:r for r in validation_rows if r['opening_trade']['id'] in ids}
    if len(selected)!=2:
        raise ValueError('missing native validation arms')
    packet=dict(schema_version=1,kind='paired_plan_outcomes',sample_status='fresh_fixed_design',
        accounting=dict(numeraire='real_usd',discount_rate=0.0,scope=SCOPE,
            resource_definition='discounted_consumption_gifts_plus_post_tax_estate_v1'),
        goals=deepcopy(design['goals']),arms=[])
    for arm in ids:
        row=selected[arm]
        if (row.get('kind')!='conditional_comparison_validation' or row.get('worlds_generated')!=0
                or row.get('execution_authority') is not False or row.get('accounting_scope')!=SCOPE
                or row.get('discount_rate')!=0):
            raise ValueError('native zero-world validation required')
        receipt=row['provenance'];_check_receipt(receipt,design)
        packet['arms'].append(dict(id=arm,label=arm,provenance=_provenance(receipt,'0'*64),outcomes=[]))
    packet=seal(packet);pair(packet,*ids)
    return packet


def export(directory, design, expected_template, *, _check_receipt=check_receipt, _provenance=provenance):
    directory=Path(directory)
    ids=[design['reference'],design['candidate']]
    # A full study includes complete monthly spending. Do not retain the
    # unused hold arm or a second copy of the entire JSONL file in memory.
    with (directory/'score.jsonl').open() as stream:
        rows=(json.loads(s) for s in stream if s.strip())
        selected=[r for r in rows if r.get('opening_trade',{}).get('id') in ids]
    if len(selected)!=2 or len({r['opening_trade']['id'] for r in selected})!=2:
        raise ValueError('expected exactly the two declared native arms')
    packet=deepcopy(expected_template)
    goal_ids=[g['id'] for g in design['goals']]
    for arm in packet['arms']:
        row=next(r for r in selected if r['opening_trade']['id']==arm['id'])
        sample=load_sample(directory/f"scores.{arm['id']}.csv",goal_ids)
        receipt=sample.receipt;_check_receipt(receipt,design)
        if row['opening_trade']!=receipt['decision']['opening_trade']:
            raise ValueError('resource row and retained receipt differ')
        check_reference_completion(row, receipt)
        resource=row['household_resources']
        check_resource_accounting(resource, receipt)
        if (resource.get('scope')!=SCOPE or resource.get('numeraire')!='real_usd'
                or resource.get('execution_authority') is not False or resource.get('time_preference')!=0
                or resource.get('worlds')!=receipt['compatibility']['worlds']):
            raise ValueError('unsupported native resource accounting')
        order=[g['id'] for g in row['goal_scorecard']]
        if len(order)!=len(goal_ids) or set(order)!=set(goal_ids):
            raise ValueError('native resource goal vector mismatch')
        arm['provenance']=_provenance(receipt,digest(dict(row=row,csv=sha256(directory/f"scores.{arm['id']}.csv"),receipt=receipt)))
        observed={}
        for path in resource['paths']:
            world=path['world_id'];o=path['observation']
            if world!=path['seed'] or world in observed:
                raise ValueError('duplicate or mismatched native world')
            if o['spending_pv_usd'] is None or o['estate_pv_usd'] is None:
                raise ValueError('native resource decomposition unavailable')
            if not math.isclose(o['resources_usd'],o['spending_pv_usd']+o['estate_pv_usd'],rel_tol=1e-10,abs_tol=.01):
                raise ValueError('native resource decomposition does not reconcile')
            observed[world]=dict(world_id=world,lifespan_months=o['lifespan_months'],
                spending_pv_usd=o['spending_pv_usd'],estate_pv_usd=o['estate_pv_usd'],
                essential_shortfall_usd=o['essential_shortfall_usd'],
                goal_scores=dict(zip(order,o['goal_scores'],strict=True)),
                goal_funded_usd=dict(zip(order,o['goal_funded_usd'],strict=True)),details=o['details'])
            for key in ('housing_periods', 'goal_funding_by_year'):
                if key in o:
                    observed[world][key] = deepcopy(o[key])
        if sorted(observed)!=design['world_ids'] or sample.seeds!=design['world_ids']:
            raise ValueError('native output does not cover the complete frozen world roster')
        for i,world in enumerate(sample.seeds):
            o=observed[world]
            if o['lifespan_months']!=sample.lifespans[i]:
                raise ValueError('native lifetime disagrees with retained evidence')
            if not math.isclose(o['essential_shortfall_usd'],sample.essentials[i],rel_tol=1e-8,abs_tol=.01):
                raise ValueError('native essential outcome disagrees with retained evidence')
            if any(not math.isclose(o['goal_scores'][g],sample.vectors[i][j],rel_tol=1e-8,abs_tol=1e-8) for j,g in enumerate(goal_ids)):
                raise ValueError('native goal score disagrees with retained evidence')
        arm['outcomes']=[observed[w] for w in design['world_ids']]
    packet=seal(packet);validate(packet);pair(packet,*ids)
    if headers(packet)!=headers(expected_template):
        raise ValueError('completed native identities differ from prebound template')
    return packet
