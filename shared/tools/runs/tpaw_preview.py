#!/usr/bin/env python3
"""Prepare shared native planning inputs and cache native Check evaluation.

Only the separate --out directory is
written; the full study, its seeds, binary and evidence stay untouched.
"""
from __future__ import annotations
import argparse
import fcntl
import hashlib
import itertools
import json
import math
from pathlib import Path
import subprocess
import sys

if __package__ in ('', None):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from tools import runtime
from tools.runs.one_tool import verify


def policy_space():
    value = json.loads(runtime.private_file('MERRILLFRONT_POLICY_SPACE').read_text())
    if (set(value) - {'presentation'} != {'schema_version','relative_risk_aversion','shares','forks'}
            or value['schema_version'] != 1):
        raise ValueError('Unsupported policy-space declaration')
    rra = value['relative_risk_aversion']
    shares = value['shares']
    if (type(rra) not in (int,float) or not math.isfinite(rra) or rra <= 0
            or not isinstance(shares,list) or not shares
            or any(type(s) not in (int,float) or not math.isfinite(s) or s != int(s) or not 0 <= s <= 100 for s in shares)
            or len(shares) != len(set(shares))):
        raise ValueError('Policy space needs positive risk aversion and distinct allocation shares')
    return value


def risk_aversion():
    return policy_space()['relative_risk_aversion']


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def atomic(path, value):
    tmp = path.with_suffix('.tmp')
    tmp.write_text(json.dumps(value, allow_nan=False))
    tmp.replace(path)


def life_specs(study, manifest):
    specs = []
    for life in manifest['lives']:
        name = life['id']
        if not name.isalnum():
            raise ValueError('invalid frozen life id')
        plan = study / f'{name}-0.yaml'
        if plan.name not in manifest['files']:
            raise ValueError('missing frozen zero-extra life')
        specs.append(dict(id=name, title=life['title'], plan=str(plan),
            child_count=life['family']['child_count'], salary_end_year=life['salary_end_year'],
            home=life['home'], housing_description=life['housing_description'],
            shared_gift_year=life.get('shared_gift_year'),
            housing_outcomes=life.get('housing_outcomes'),
            family_spending_assumptions=life.get('family_spending_assumptions', []),
            recurring_line_prefixes=sorted({name.rsplit('_',1)[0]+'_' for name in life.get('recurring_line_names', [])}),
            input_limitations=life['input_limitations']))
    return specs


def fork_tree(specs):
    """Validate the explicitly declared decision tree; never invent household choices."""
    forks = policy_space()['forks']
    ids = {s['id'] for s in specs}
    if (not isinstance(forks,dict) or 'root' not in forks or len(ids) != len(specs)
            or not ids or forks['root'].get('parent') is not None
            or set(forks['root'].get('lives',[])) != ids):
        raise ValueError('Policy forks must cover exactly the prepared life ids')
    for name, fork in forks.items():
        if (not isinstance(fork,dict) or set(fork) != {'year','parent','lives'}
                or type(fork['year']) is not int or not 1900 <= fork['year'] <= 2300
                or not isinstance(fork['lives'],list) or not fork['lives']
                or len(set(fork['lives'])) != len(fork['lives'])
                or not set(fork['lives']) <= ids):
            raise ValueError('Malformed policy fork')
        seen = {name}; current = name
        while current != 'root':
            parent = forks[current]['parent']
            if parent not in forks or parent in seen:
                raise ValueError('Policy forks must form a rooted acyclic tree')
            if (forks[parent]['year'] >= forks[current]['year']
                    or not set(forks[current]['lives']) <= set(forks[parent]['lives'])):
                raise ValueError('Policy forks must preserve parent lives and advance time')
            seen.add(parent); current = parent
    for parent in forks:
        covered = [life for fork in forks.values() if fork['parent'] == parent for life in fork['lives']]
        if len(set(covered)) != len(covered):
            raise ValueError('Sibling policy forks must not overlap')
    return forks


def fork_ancestors(forks, fork):
    out = []
    while forks[fork]['parent']:
        fork = forks[fork]['parent']
        out.append(fork)
    return out[::-1]


def fork_structure(inputs, specs):
    """Declare branches from native input descriptions, without scoring futures.

    Preserve the existing tightest scheduled-forecast source rule. Its allowance
    comes from the shared controller; it is not a simulated household outcome
    or the captured native accounting reference. Allocation search evaluates
    the resulting declarations separately.
    """
    if (inputs.get('kind') != 'conditional_planning_inputs'
            or type(inputs.get('worlds_generated')) is not int or inputs['worlds_generated'] != 0
            or inputs.get('recommendation_eligible') is not False
            or inputs.get('relative_risk_aversion') != risk_aversion()
            or inputs.get('forecast_budget_scope') !=
                'scheduled_policy_inputs_only_not_simulated_outcomes_or_captured_accounting_reference'
            or not inputs.get('bundle_sha256')):
        raise ValueError('Native planning inputs lack their declared scope or identity')
    forks = fork_tree(specs)
    policies = inputs['policies']
    by_life = {p['life']: p for p in policies}
    if len(by_life) != len(policies) or set(by_life) != {s['id'] for s in specs}:
        raise ValueError('Native planning inputs must cover every declared life exactly once')
    current = inputs['current_liquid_stock_percent']
    if not math.isfinite(current) or not 0 <= current <= 100:
        raise ValueError('Native planning inputs have an invalid current stock share')
    lives = {}
    for life, row in by_life.items():
        budget = row['opening_forecast_budget']
        if (not math.isfinite(budget['extra_monthly_usd']) or budget['extra_monthly_usd'] < 0
                or not math.isfinite(budget['equity_fraction'])
                or not 0 <= budget['equity_fraction'] <= 1
                or type(budget['scheduled_targets_funded']) is not bool):
            raise ValueError('Invalid native opening forecast budget')
        lives[life] = dict(forecast_budget=budget, fingerprint=row['plan_fingerprint'],
                           title=next(s.get('title',life) for s in specs if s['id']==life))
    for fork in forks.values():
        fork['source'] = min(fork['lives'], key=lambda life:
            (lives[life]['forecast_budget']['extra_monthly_usd'], life))
    shares = {str(int(v)):v for v in policy_space()['shares'] if abs(v-current) > 1e-9}
    shares['now'] = current
    result = dict(kind='conditional_fork_inputs', schema_version=1,
        bundle_sha256=inputs['bundle_sha256'], as_of=inputs['as_of'],
        relative_risk_aversion=risk_aversion(), current_stock_percent=current,
        shares=dict(sorted(shares.items(), key=lambda kv:kv[1])), forks=forks, lives=lives,
        presentation=policy_space().get('presentation',{}),
        portfolio=inputs['portfolio'], accounts=inputs['accounts'],
        source_selection='minimum_opening_scheduled_forecast_allowance',
        forecast_budget_scope=inputs['forecast_budget_scope'],
        native_input_policies=policies, worlds_generated=0, recommendation_eligible=False)
    if 'market_inputs' in inputs:
        result['market_inputs'] = inputs['market_inputs']
    if 'opening_valuation' in inputs:
        result['opening_valuation'] = inputs['opening_valuation']
    return result


def checked_chain(chain, specs):
    """A life's shared stretches: who decides spending, until when, at what stock share."""
    ids = {l['id'] for l in specs}
    if not isinstance(chain, list) or len(chain) > len({f['year'] for f in policy_space()['forks'].values()}):
        raise ValueError('invalid chain')
    for segment in chain:
        if not isinstance(segment, dict) or set(segment) != {'life', 'until_year', 'held_stock'}:
            raise ValueError('invalid chain segment')
        share = segment['held_stock']
        if segment['life'] not in ids or segment['until_year'] not in {f['year'] for f in policy_space()['forks'].values()}:
            raise ValueError('invalid chain segment')
        if isinstance(share, bool) or not isinstance(share, (int, float)) or not 0 <= share <= 1:
            raise ValueError('invalid chain share')
    if [s['until_year'] for s in chain] != sorted({s['until_year'] for s in chain}):
        raise ValueError('chain must be in date order')
    return chain


def run(args):
    study, binary, out = args.study.resolve(), args.bin.resolve(), args.out.resolve()
    if out == study or out.is_relative_to(study):
        raise ValueError('preview output must be outside the immutable study')
    raw = sys.stdin.read(65537)
    if len(raw) > 65536:
        raise ValueError('request too large')
    request = json.loads(raw)
    if isinstance(request, dict) and 'forks' in request:
        raise ValueError('Legacy fork simulation is retired; use the shared native coordinator')
    wants_inputs = (isinstance(request, dict) and request.get('planning_inputs') is True
                    and set(request) <= {'planning_inputs', 'lot_selection'})
    wants_native = isinstance(request, dict) and request.get('native_policy') is True
    if getattr(args, 'recommendation', None) is not None and (
            wants_native or wants_inputs or getattr(args, 'native_evaluation', None) is None):
        raise ValueError('A published recommendation requires native Check evaluation')
    allowed = {'selected', 'chain', 'native_policy', 'spending', 'accounted_reference', 'market_inputs', 'lot_selection'} if wants_native else {'selected', 'chain'}
    if not wants_inputs and (not isinstance(request, dict) or not {'selected'} <= set(request) <= allowed):
        raise ValueError('request requires selected life ids, or native planning inputs')
    if not (wants_inputs or wants_native) and getattr(args, 'native_evaluation', None) is None:
        raise ValueError('Check requires shared native evaluation; legacy simulation is retired')
    # Fresh requests on the shared native route use the reference produced by
    # its accounting loop. Explicit retained declarations remain reproducible.
    accounted_reference = request.get('accounted_reference',
                                      getattr(args, 'native_evaluation', None) is not None)
    if type(accounted_reference) is not bool:
        raise ValueError('accounted_reference must be boolean')
    spending = request.get('spending', 'planned_spending')
    if wants_native and spending not in ('planned_spending', 'tpaw'):
        raise ValueError('unknown native spending policy')
    if 'market_inputs' in request and (not isinstance(request['market_inputs'], str) or not request['market_inputs']):
        raise ValueError('native market_inputs requires a manifest path')
    selected = [] if wants_inputs else request['selected']
    if not wants_inputs and (not isinstance(selected, list) or not selected or any(not isinstance(s, str) for s in selected)):
        raise ValueError('select one or more life ids')
    if len(set(selected)) != len(selected):
        raise ValueError('select distinct lives')
    manifest = json.loads((study / 'manifest.json').read_text())
    verify(study, manifest)
    specs = life_specs(study, manifest)
    if wants_inputs:
        selected = sorted(s['id'] for s in specs)
    if not set(selected) <= {l['id'] for l in specs}:
        raise ValueError('unknown life id')
    chain = None if 'chain' not in request else checked_chain(request['chain'], specs)
    if chain is not None and len(selected) != 1:
        raise ValueError('a chain applies to exactly one life')
    identity = dict(manifest_sha256=sha(study / 'manifest.json'), executable_sha256=sha(binary),
                    bridge_sha256=sha(Path(__file__)),
                    policy_space_sha256=sha(runtime.private_file('MERRILLFRONT_POLICY_SPACE')))
    evaluation_path = getattr(args, 'native_evaluation', None)
    evaluation = None
    evaluation_hash = None
    opening_payload = {}
    if evaluation_path is not None:
        sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
        from tools.runs import native_opening
        evaluation_path = evaluation_path.resolve()
        evaluation_hash = sha(evaluation_path)
        evaluation = json.loads(evaluation_path.read_text())
        opening_payload, opening_identity = native_opening.preparation(evaluation)
        if opening_payload:
            identity['opening_valuation_sources'] = opening_identity
    valuation_path = study / 'account-valuation.json'
    valuation = json.loads(valuation_path.read_text()) if valuation_path.exists() else None
    key = hashlib.sha256(json.dumps(identity, sort_keys=True).encode()).hexdigest()
    out.mkdir(parents=True, exist_ok=True)
    bundle = out / f'{key}.bundle.json'
    with (out / 'lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not bundle.exists():
            prepared = subprocess.check_output([str(binary), 'tpaw-preview', 'prepare', '--request', '-'],
                input=json.dumps(dict(lives=specs, **(opening_payload or
                    ({"account_valuation": valuation} if valuation else {})))), text=True, timeout=180)
            prepared = json.loads(prepared)
            if evaluation is not None:
                native_opening.validate_prepared(prepared, opening_payload, opening_identity)
            atomic(bundle, prepared)
    if evaluation is not None:
        native_opening.validate_prepared(json.loads(bundle.read_text()), opening_payload, opening_identity)
        if sha(evaluation_path) != evaluation_hash:
            raise ValueError('Native evaluation configuration changed during preparation')
        if native_opening.preparation(evaluation) != (opening_payload, opening_identity):
            raise ValueError('Opening valuation changed during preparation')
    if wants_native or wants_inputs:
        # Cheap read-only export. Always recheck the staged source fingerprints;
        # a cached payload must not bypass native admission after a file changes.
        payload = dict(selected=selected, relative_risk_aversion=risk_aversion(),
                       chain=chain or [], spending=spending)
        if accounted_reference:
            payload['accounted_reference'] = True
        if 'lot_selection' in request:
            payload['lot_selection'] = request['lot_selection']
        if 'market_inputs' in request:
            payload['market_inputs'] = str(Path(request['market_inputs']).resolve())
        if evaluation_path is not None:
            sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
            from tools.runs import native_check
            native_check.bind_lot_selection(payload, evaluation)
            configured = evaluation['settings'].get('market_inputs')
            if configured is not None:
                if not isinstance(configured, str) or not configured:
                    raise ValueError('Native evaluation market_inputs requires a manifest path')
                configured = str(Path(configured).resolve())
            if 'market_inputs' in payload and payload['market_inputs'] != configured:
                raise ValueError('Requested native market differs from the shared evaluation configuration')
            if configured is not None:
                payload['market_inputs'] = configured
        result = json.loads(subprocess.check_output(
            [str(binary), 'tpaw-preview', 'planning-inputs' if wants_inputs else 'native-policy',
             '--bundle', str(bundle), '--request', '-'],
            input=json.dumps(payload), text=True, timeout=180))
        kind = 'conditional_planning_inputs' if wants_inputs else 'conditional_native_policy_inputs'
        if result.get('recommendation_eligible') is not False or result.get('kind') != kind:
            raise ValueError('invalid native policy export')
        if result.get('bundle_sha256') != sha(bundle):
            raise ValueError('native policy bundle identity changed')
        if evaluation_path is not None and sha(evaluation_path) != evaluation_hash:
            raise ValueError('Native evaluation configuration changed during export')
        if wants_inputs:
            result = fork_structure(result, specs)
        result.update(identity)
        print(json.dumps(result, allow_nan=False))
        return
    if getattr(args, 'native_evaluation', None) is not None:
        # Migration entry point: the server supplies a complete common model
        # configuration. Never silently reuse the legacy preview's tax drag or
        # real-TIPS defaults for native household accounting.
        sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
        from tools.runs import native_check
        recommendation_path = getattr(args, 'recommendation', None)
        recommendation = None
        if recommendation_path is not None:
            from tools.comparison.study import read_sealed
            recommendation = read_sealed(recommendation_path)
        exports = {}
        for mode in native_check.MODES:
            payload = dict(selected=selected, relative_risk_aversion=risk_aversion(),
                           chain=chain or [], spending=mode, accounted_reference=True)
            if 'market_inputs' in evaluation['settings']:
                payload['market_inputs'] = evaluation['settings']['market_inputs']
            if recommendation is not None:
                references = [recommendation['native_policies'][life].get('accounted_reference', False)
                              for life in selected]
                if any(type(value) is not bool for value in references) or len(set(references)) != 1:
                    raise ValueError('Retained lives require one reference mode; evaluate different modes separately')
                payload['accounted_reference'] = references[0]
                selections = [recommendation['native_policies'][life].get('accounting', {}).get(
                    'lot_selection', 'proportional') for life in selected]
                if any(not isinstance(value, str) for value in selections) or len(set(selections)) != 1:
                    raise ValueError('Retained lives require one lot-selection policy; evaluate different policies separately')
                payload['lot_selection'] = selections[0]
            native_check.bind_lot_selection(payload, evaluation)
            exports[mode] = json.loads(subprocess.check_output(
                [str(binary), 'tpaw-preview', 'native-policy', '--bundle', str(bundle), '--request', '-'],
                input=json.dumps(payload), text=True, timeout=180))
            if exports[mode].get('bundle_sha256') != sha(bundle):
                raise ValueError('Native policy bundle identity changed')
        prepared = json.loads(bundle.read_text())
        metadata = dict(as_of=prepared['as_of'], cad_usd=prepared['cad_usd'],
            lives=[dict(id=l['spec']['id'], title=l['spec']['title'], fingerprint=l['fingerprint'])
                   for l in prepared['lives']])
        if recommendation is not None:
            evaluation = native_check.published_evaluation(recommendation, evaluation)
        opening = None if recommendation is None else native_check.published_opening(
            recommendation, exports, evaluation, chain or [])
        result = native_check.evaluate(exports, metadata, binary, evaluation, out/'native',
            context_id=None, chain=chain or [], allow_compute=args.compute_native, opening=opening)
        if recommendation is not None and read_sealed(recommendation_path) != recommendation:
            raise ValueError('Recommendation changed during calculation')
        if sha(evaluation_path) != evaluation_hash:
            raise ValueError('Native evaluation configuration changed during calculation')
        print(json.dumps(result, allow_nan=False))
        return
if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--study', type=Path, required=True)
    p.add_argument('--bin', type=Path, required=True)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--native-evaluation', type=Path,
                   help='Explicit shared native settings and world roster; reads completed results by default')
    p.add_argument('--compute-native', action='store_true',
                   help='Allow missing native Check trajectories to be calculated')
    p.add_argument('--recommendation', type=Path,
                   help='Immutable published recommendation to evaluate with the native engine')
    run(p.parse_args())
