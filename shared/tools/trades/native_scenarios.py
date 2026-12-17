"""Paired household-fact sensitivity using the existing native trade evaluator.

The first supported family varies declared historical currency costs only.
It does not derive those costs, change the baskets, pool personal lives, or
implement a welfare calculation. A stable exploratory choice is not confirmation
or permission to publish. Tax-rule and market-risk scenarios remain separate.
"""
from copy import deepcopy
from decimal import Decimal, InvalidOperation
import hashlib
import json
from pathlib import Path
import re

from . import native_accounting, native_choice, native_jobs, native_search
from .identity import digest
from tools.comparison.contract import seal
from tools.comparison.native_audit import sha
from tools.comparison.study import read_sealed, write


def currency_frame(job):
    """Compare all source facts except the explicitly supported cost leaves."""
    source = native_accounting.source(job)
    if source is None:
        raise ValueError('Every scenario and life requires explicit accounting evidence')
    raw = Path(source['path']).read_bytes()
    if hashlib.sha256(raw).hexdigest() != source['sha256']:
        raise ValueError('Scenario evidence changed while reading')
    evidence = json.loads(raw)
    if not isinstance(evidence.get('provenance'), str) or not evidence['provenance'].strip():
        raise ValueError('Each currency-cost scenario needs labeled provenance')
    evidence.pop('provenance')
    costs = {}

    def take(record, key, identity):
        value = record[key]
        try:
            number = Decimal(value) if isinstance(value, str) else None
        except InvalidOperation:
            number = None
        if number is None or not number.is_finite() or number < 0:
            raise ValueError('Scenario costs must be explicit nonnegative decimal strings')
        costs[identity] = value
        record[key] = None

    for owner in sorted(evidence.get('usd_currency_cost_cad', {})):
        take(evidence['usd_currency_cost_cad'], owner, ('usd_currency_cost_cad', owner))
    for account, record in sorted(evidence.get('cad_cash', {}).items()):
        take(record, 'cost_usd', ('cad_cash', account))
    for account, record in sorted(evidence.get('broker_cash', {}).items()):
        if record.get('cad') is not None:
            take(record['cad'], 'cost_usd', ('broker_cash_cad', account))
    if not costs:
        raise ValueError('A currency-cost family must declare historical costs')
    # The unchanged JSON shape preserves owners/accounts, quantities, currency
    # treatment, tax policy, property scope, report history and source identity.
    return evidence, costs


def family(inputs_by_case, nominal):
    if (not isinstance(inputs_by_case, dict) or not 2 <= len(inputs_by_case) <= 9
            or nominal not in inputs_by_case
            or any(not isinstance(k, str) or not re.fullmatch(r'[a-z][a-z0-9_-]{0,39}', k)
                   for k in inputs_by_case)):
        raise ValueError('Declare 2–9 named currency-cost scenarios and their nominal case')
    common = None
    declarations = {}
    for name, inputs in sorted(inputs_by_case.items()):
        if (inputs.get('kind') != 'selected_life_joint_inputs'
                or inputs.get('schema_version') != 1
                or inputs.get('recommendation_eligible') is not False
                or inputs.get('execution_authority') is not False
                or inputs.get('inputs_id') != digest({k:v for k,v in inputs.items() if k != 'inputs_id'})
                or not inputs.get('selected')
                or inputs['selected'] != sorted(set(inputs['selected']))
                or [j['life'] for j in inputs['jobs']] != inputs['selected']):
            raise ValueError('Scenarios require complete bound joint trade inputs')
        frame = deepcopy(inputs)
        frame.pop('inputs_id')
        values = {}
        for job in frame['jobs']:
            evidence, costs = currency_frame(job)
            job['opening_accounting'] = evidence
            values[job['life']] = [dict(field=list(key), value=value) for key,value in sorted(costs.items())]
        if common is not None and frame != common:
            raise ValueError('Currency scenarios changed something other than declared historical costs')
        common = frame
        declarations[name] = values
    return common, declarations


def prepare(inputs_by_case, binary, settings, worlds, excluded, destination, *, nominal,
            path_budget, phase='exploration', batch_size=2):
    """Preflight the entire fixed family before generating any futures."""
    frame, declarations = family(inputs_by_case, nominal)
    if phase not in ('exploration', 'synthetic'):
        raise ValueError('Input sensitivity cannot claim independent confirmation')
    native_jobs.partition(worlds, batch_size)
    if set(worlds) & set(excluded):
        raise ValueError('Scenario worlds overlap the excluded/reserved inventory')
    count = len(inputs_by_case)*len(frame['selected'])*(1+len(frame['request']['candidates']))*len(worlds)
    if type(path_budget) is not int or path_budget < count:
        raise ValueError(f'Currency sensitivity requires {count} path evaluations within its declared budget')
    root = Path(destination).resolve()
    root.mkdir(parents=True, exist_ok=False, mode=0o700)
    engine = native_search.snapshot(binary, root/'finplan', executable=True)
    records = {}
    for name, inputs in sorted(inputs_by_case.items()):
        folder = root/name
        binding = native_jobs.preflight(inputs, engine, settings, worlds, folder,
            phase=phase, excluded_worlds=excluded, batch_size=batch_size)
        records[name] = dict(directory=str(folder), binding_sha256=binding['content_sha256'])
    design = seal(dict(schema_version=1, kind='native_currency_cost_sensitivity_design',
        nominal=nominal, cases=records, world_ids=worlds, excluded_worlds=sorted(set(excluded)),
        phase=phase, common_inputs_sha256=digest(frame), declared_costs=declarations,
        path_evaluations=count, path_budget=path_budget, source_sha256=sha(__file__),
        recommendation_eligible=False, execution_authority=False))
    write(root/'design.json', design)
    check(root)
    return design


def check(directory):
    root = Path(directory).resolve()
    design = read_sealed(root/'design.json')
    if (design.get('kind') != 'native_currency_cost_sensitivity_design'
            or design.get('schema_version') != 1 or design.get('source_sha256') != sha(__file__)
            or design.get('phase') not in ('exploration', 'synthetic')
            or design.get('recommendation_eligible') is not False
            or design.get('execution_authority') is not False):
        raise ValueError('A current fixed household-fact scenario design is required')
    loaded = {}
    settings = None
    for name, record in sorted(design['cases'].items()):
        folder, binding, inputs = native_jobs.bound(record['directory'])
        if (folder != root/name or record['binding_sha256'] != binding['content_sha256']
                or binding['engine'] != str(root/'finplan')
                or binding['world_ids'] != design['world_ids']
                or binding['excluded_worlds'] != design['excluded_worlds']
                or binding['phase'] != design['phase']):
            raise ValueError('Scenario execution differs from its declared paired design')
        if settings is not None and settings != binding['settings']:
            raise ValueError('Currency scenarios changed the market or execution settings')
        settings = binding['settings']
        loaded[name] = inputs
    frame, declarations = family(loaded, design['nominal'])
    count = len(loaded)*len(frame['selected'])*(1+len(frame['request']['candidates']))*len(design['world_ids'])
    if (digest(frame) != design['common_inputs_sha256'] or declarations != design['declared_costs']
            or set(design['world_ids']) & set(design['excluded_worlds'])
            or count != design['path_evaluations'] or type(design['path_budget']) is not int
            or design['path_budget'] < count):
        raise ValueError('Scenario facts or compute budget changed after preflight')
    return root, design, loaded


def run(directory):
    root, design, inputs = check(directory)
    if (root/'started.json').exists() or any(
            (Path(r['directory'])/'started.json').exists() for r in design['cases'].values()):
        raise FileExistsError('Scenario evaluation already started; preserve the attempt')
    with (root/'started.json').open('x') as stream:
        json.dump(dict(design_sha256=design['content_sha256']), stream)
    for name, record in sorted(design['cases'].items()):
        check(root)  # All cases, not just the one about to run.
        native_jobs.run(record['directory'])
    reports = {}
    for name, record in sorted(design['cases'].items()):
        _, binding, actual, outcomes, comparisons = native_choice.compare_run(record['directory'])
        if actual != inputs[name] or binding['content_sha256'] != record['binding_sha256']:
            raise ValueError('Completed scenario differs from its preflight')
        choice = native_choice.choose(binding, comparisons, actual['reference'])
        reports[name] = dict(binding_sha256=binding['content_sha256'],
            outcomes_sha256=outcomes['content_sha256'], comparisons=comparisons,
            provisional_id=choice['provisional_id'], reason=choice['reason'])
    check(root)
    choices = {r['provisional_id'] for r in reports.values()}
    result = seal(dict(schema_version=1, kind='native_currency_cost_sensitivity',
        design_sha256=design['content_sha256'], nominal=design['nominal'], cases=reports,
        same_provisional_choice=len(choices) == 1,
        scope='declared_currency_costs_on_paired_exploratory_futures',
        independent_confirmation=False, personal_life_probabilities=None,
        recommendation_eligible=False, execution_authority=False))
    write(root/'result.json', result)
    return result
