"""Presentation of completed native Check trajectories; no simulation or policy.

Personal lives stay separate. Statistics use original observations across all
declared worlds, never averages of worker-batch quantiles. Missing opening
budgets are not silently dropped when describing available spending.
"""
from copy import deepcopy
import hashlib
import json
import math
from pathlib import Path
from statistics import fmean, median, quantiles

from tools.comparison.contract import seal
from tools.comparison.batches import compatible_receipt
from tools.comparison.native import reference_declaration
from tools.runs import native_policy_cache
from tools.runs.native_policy_cache import observations
from tools.trades import native_accounting, native_accounting_prepare, native_market

MODES = ('planned_spending', 'tpaw')


def current_opening(evaluation):
    """Load an explicitly configured snapshot; Rust admits its financial facts."""
    source = evaluation.get('current_holdings')
    if source is None:
        return None
    from tools.trades.native_jobs import current_holdings
    # Reuse the exact file-identity boundary, not a second source parser.
    declared = native_accounting.source(dict(opening_accounting=source))
    data = Path(declared['path']).read_bytes()
    if hashlib.sha256(data).hexdigest() != declared['sha256']:
        raise ValueError('Current holdings changed while reading the snapshot')
    return current_holdings(json.loads(data))


def published_settings_match(record, configured):
    """A retained copy can move; both copies must match the published bytes.

    Only the two files snapshotted by native_search get this treatment. Scalar
    options and path-sensitive market manifests still require exact equality.
    """
    retained = record.get('evaluation_settings')
    if not isinstance(retained, dict) or set(retained) != set(configured):
        return False
    sources = record.get('source_files', {})
    for key, actual in configured.items():
        expected = retained[key]
        if key not in ('lifecycle_template', 'security_risk') or actual is None or expected is None:
            if expected != actual:
                return False
            continue
        if not isinstance(actual, str) or not isinstance(expected, str):
            return False
        identity = sources.get(expected)
        if not identity or sources.get(actual) != identity:
            return False
        for value in (actual, expected):
            path = Path(value)
            if (not path.is_absolute() or not path.is_file()
                    or hashlib.sha256(path.read_bytes()).hexdigest() != identity):
                return False
    return True


def published_opening(record, exports, evaluation, chain):
    """Admit the same published basket, policy and model before any cache lookup."""
    if (record != seal(record) or record.get('kind') != 'household_joint_recommendation'
            or record.get('recommendation_eligible') is not True
            or record.get('execution_authority') is not False
            or not published_settings_match(record, evaluation['settings'])):
        raise ValueError('Check requires the published native recommendation and model settings')
    selected = None
    for mode in MODES:
        if native_market.exported(exports[mode]) != record.get('market_inputs'):
            raise ValueError('Check market differs from the published recommendation')
        policies = exports[mode]['policies']
        names = [p['life'] for p in policies]
        if selected is None:
            selected = names
        if names != selected or len(names) != 1 or not set(names) <= set(record['selected']):
            raise ValueError('Check must evaluate one life from the published recommendation')
        for policy in policies:
            expected = deepcopy(record['native_policies'][policy['life']])
            expected['spending'] = mode
            actual = deepcopy(policy['params'])
            actual.setdefault('spending', 'planned_spending')
            if expected != actual or record['policy']['chains'][policy['life']] != chain:
                raise ValueError('Check continuation differs from the published recommendation')
    published = native_accounting.sources(record.get('opening_accounting'), selected)
    configured = native_accounting.sources(evaluation.get('opening_accounting'), selected)
    if published != configured:
        raise ValueError('Check accounting evidence differs from the published recommendation')
    request = deepcopy(record['opening_request'])
    if request['candidates'] != [record['candidate']]:
        raise ValueError('Published opening request differs from its selected basket')
    opening = dict(recommendation_id=record['content_sha256'],
                   candidate_id=record['candidate']['id'], request=request)
    from tools.trades.native_jobs import validate_opening
    validate_opening(opening)
    return opening


def published_evaluation(record, evaluation):
    """Reuse the published preparation after checking its configured origin."""
    declared = evaluation.get('opening_accounting_source')
    if declared is None:
        return evaluation
    if evaluation.get('opening_accounting') is not None:
        raise ValueError('Declare original accounting or prepared life files, not both')
    sources = native_accounting_prepare.require_origin(record.get('opening_accounting'), declared)
    result = deepcopy(evaluation)
    result.pop('opening_accounting_source')
    result['opening_accounting'] = sources
    return result


def configured_lot_selection(evaluation):
    """Transport the shared declaration; Rust owns supported policy semantics."""
    if 'lot_selection' not in evaluation:
        return None
    value = evaluation['lot_selection']
    if not isinstance(value, str) or not value.strip():
        raise ValueError('Native evaluation lot_selection requires an explicit policy name')
    return value


def bind_lot_selection(payload, evaluation):
    declared = configured_lot_selection(evaluation)
    if declared is not None:
        if 'lot_selection' in payload and payload['lot_selection'] != declared:
            raise ValueError('Native lot-selection policy differs from the shared evaluation configuration')
        payload['lot_selection'] = declared


def require_lot_selection(params, evaluation):
    declared = configured_lot_selection(evaluation)
    actual = params.get('accounting', {}).get('lot_selection', 'proportional')
    if declared is not None and actual != declared:
        raise ValueError('Native export lot-selection policy differs from the shared evaluation configuration')


def evaluate(exports, metadata, binary, evaluation, directory, *, context_id, chain,
             allow_compute=False, opening=None):
    """Shared worker/cache caller; all policies are admitted before computing.

    Model settings and world rosters are explicitly supplied by the caller, not
    defaulted independently from Optimize. An explicitly supplied published
    basket uses the same native opening accounting as Optimize; without one,
    this evaluates current holdings under the supplied Plan policy.
    """
    required = {'settings', 'worlds', 'phase', 'excluded_worlds'}
    if (set(exports) != set(MODES) or not required <= set(evaluation)
            or set(evaluation) - required - {'opening_accounting', 'opening_accounting_source', 'current_holdings', 'lot_selection'}):
        raise ValueError('Declare both policies and the complete native evaluation')
    configured_opening = current_opening(evaluation) if opening is None else None
    if opening is None:
        opening = configured_opening
    normalized = []
    markets = [native_market.exported(exports[mode]) for mode in MODES]
    if markets[0] != markets[1]:
        raise ValueError('Check exports differ beyond the declared spending rule')
    for mode in MODES:
        policies = deepcopy(exports[mode]['policies'])
        for policy in policies:
            require_lot_selection(policy['params'], evaluation)
            if policy['params'].pop('spending', 'planned_spending') != mode:
                raise ValueError('Native spending trajectory has the wrong policy')
            # Native export hashes the complete policy, including its spending
            # rule. Compare the remaining inputs, not that necessarily different
            # derived label. The unmodified policies still go through native
            # admission and source-bound cache validation below.
            policy.pop('policy_sha256', None)
        normalized.append(policies)
    if normalized[0] != normalized[1] or exports[MODES[0]]['bundle_sha256'] != exports[MODES[1]]['bundle_sha256']:
        raise ValueError('Check exports differ beyond the declared spending rule')
    receipts, missing = {}, []
    def get(mode, compute):
        return native_policy_cache.evaluate(exports[mode], binary, evaluation['settings'],
            evaluation['worlds'], directory, phase=evaluation['phase'],
            excluded_worlds=evaluation['excluded_worlds'], allow_compute=compute, opening=opening,
            opening_accounting=evaluation.get('opening_accounting'),
            opening_accounting_source=evaluation.get('opening_accounting_source'))
    for mode in MODES:
        try:
            receipts[mode] = get(mode, False)
        except native_policy_cache.CalculationRequired:
            missing.append(mode)
    if missing and not allow_compute:
        raise native_policy_cache.CalculationRequired('The native Check trajectories require an explicit calculation')
    for mode in missing:
        receipts[mode] = get(mode, True)
    if configured_opening is not None and current_opening(evaluation) != configured_opening:
        raise ValueError('Current holdings changed during evaluation')
    return compare(receipts, metadata, context_id=context_id, chain=chain)


def distribution(values):
    if not values:
        return None
    if any(type(x) not in (int, float) or not math.isfinite(x) for x in values):
        raise ValueError('Nonfinite native observation')
    deciles = quantiles(values, n=10, method='inclusive') if len(values) > 1 else values * 9
    return dict(count=len(values), mean=fmean(values), p10=deciles[0], p50=median(values), p90=deciles[8])


def annual_essentials(paths):
    """Calendar-year diagnostic from complete native monthly scoring inputs.

    The one-percent threshold is the existing Plan/Check reporting definition,
    not a new decision rule. Partial boundary/death years retain exactly their
    lived months; no missing month is filled or annualized into a full year.
    """
    worst = []
    for path in paths:
        periods = path.get('details', {}).get('essential_periods')
        if periods is None:
            return None
        calendar = path['flexible_spending_periods']
        if ([p['month'] for p in periods] != list(range(path['lifespan_months']))
                or len(calendar) != path['lifespan_months']):
            raise ValueError('Annual essentials require every lived native month')
        years = {}
        for period, month in zip(periods, calendar, strict=True):
            need, shortfall = period['need_usd'], period['shortfall_usd']
            if not 0 <= shortfall <= need or not math.isfinite(need):
                raise ValueError('Invalid native essential period')
            values = years.setdefault(month['year'], [0.,0.])
            values[0] += need
            values[1] += shortfall
        worst.append(max((shortfall/need if need else 0. for need,shortfall in years.values()), default=0.))
    return dict(threshold_fraction=.01, paths=len(paths),
                paths_with_year_above_threshold=sum(x > .01 for x in worst),
                worst_year_fraction=distribution(worst))


def life_case(life):
    if (life != seal(life) or life.get('kind') != 'conditional_policy_life_observations'
            or life.get('execution_authority') is not False or not life.get('paths')):
        raise ValueError('Complete native life observations required')
    paths = life['paths']
    budgets = [p.get('opening_budget') for p in paths]
    complete = all(b is not None for b in budgets)
    funded = sum(b is not None and b['current_targets_funded'] for b in budgets)
    # A conditional quantile over only funded paths would hide the unfunded mass.
    extra = distribution([b['extra_after_scheduled_usd'] for b in budgets]) if complete and funded == len(paths) else None
    months = {}
    for path in paths:
        for month in path['flexible_spending_periods']:
            key = (month['year'], month['month'])
            months.setdefault(key, []).append(month)
    goals = [dict(g, score=distribution([p['goal_scores'][g['id']] for p in paths]),
                  funded_usd=distribution([p['goal_funded_usd'][g['id']] for p in paths])
                  if g.get('funding_unit') == 'real_usd' else None) for g in life['goals']]
    return dict(life_id=life['life'], paths=len(paths), goals=goals,
        opening=dict(observed_paths=sum(b is not None for b in budgets), funded_paths=funded,
            extra_after_scheduled_usd=extra,
            essential_target_usd=distribution([b['essential_target_usd'] for b in budgets]) if complete else None,
            flexible_target_usd=distribution([b['flexible_target_usd'] for b in budgets]) if complete else None),
        essential_shortfall_paths=sum(p['essential_shortfall_usd'] > 0 for p in paths),
        annual_essentials=annual_essentials(paths),
        months=[dict(year=year, month=month, alive_paths=len(rows),
            planned_flexible_usd=distribution([r['planned_flex'] for r in rows]),
            realized_flexible_usd=distribution([r['realized_flex_plus_disc'] for r in rows]))
            for (year, month), rows in sorted(months.items())],
        binding_sha256=life['binding_sha256'], completion_sha256=life['completion_sha256'])


def compare(receipts, metadata, *, context_id, chain):
    """Read two declared spending continuations of the same household policy.

    The caller provides complete native cache receipts. Native admission/audit
    occurs in observations(); no retrospective selection or new MC occurs here.
    """
    if set(receipts) != set(MODES):
        raise ValueError('Both native spending trajectories are required')
    selected = receipts[MODES[0]]['selected']
    worlds = receipts[MODES[0]]['worlds']
    opening = receipts[MODES[0]].get('opening')
    if any(r.get('opening') != opening for r in receipts.values()):
        raise ValueError('Check trajectories require the same opening holdings or basket')
    if any(r.get('opening_accounting') != receipts[MODES[0]].get('opening_accounting') for r in receipts.values()):
        raise ValueError('Check trajectories require the same accounting evidence')
    if not selected or any(r['selected'] != selected or r['worlds'] != worlds for r in receipts.values()):
        raise ValueError('Check trajectories require the same lives and worlds')
    sources = {life['id']: life for life in metadata['lives']}
    if len(sources) != len(metadata['lives']) or not set(selected) <= set(sources):
        raise ValueError('Life display metadata is incomplete')
    if type(metadata['cad_usd']) not in (float, int) or not math.isfinite(metadata['cad_usd']) or metadata['cad_usd'] <= 0:
        raise ValueError('Valid opening currency quote required')
    cases = {mode: [] for mode in MODES}
    streams = [observations(receipts[mode]) for mode in MODES]
    for a, b in zip(*streams, strict=True):
        frames = []
        provenance = []
        for mode, life in zip(MODES, (a, b), strict=True):
            frame = deepcopy(life['policy'])
            if frame['params'].pop('spending', 'planned_spending') != mode:
                raise ValueError('Native spending trajectory has the wrong policy')
            frames.append(frame)
            admitted = deepcopy(life['provenance'])
            if admitted['decision']['params'].get('accounted_reference', False):
                reference_declaration(admitted)
                # Each spending rule has its own predeclared continuation
                # reference. Permit only that rule to differ in its inputs;
                # engine, opening book, control world and accounting must match.
                reference = admitted['decision']['accounted_reference']
                reference.pop('input_sha256')
                for policy in ('policy', 'prepared_policy'):
                    reference['inputs'][policy].pop('spending', None)
            admitted['decision']['params'].pop('spending', None)
            provenance.append(admitted)
            if (sources[life['life']]['fingerprint'] != frame['params']['own_source']['fingerprint']
                    or metadata['cad_usd'] != frame['params']['accounting']['currency']['initial_cad_to_usd']
                    or metadata['as_of'] != life['resource_frame']['worlds']['evaluation_date']):
                raise ValueError('Check display metadata differs from the native household')
        compatible_receipt(*provenance, single_opening=opening is not None)
        if (a['life'] != b['life'] or frames[0] != frames[1] or a['goals'] != b['goals']
                or a['resource_frame'] != b['resource_frame']
                or [(p['world_id'], p['lifespan_months']) for p in a['paths']]
                != [(p['world_id'], p['lifespan_months']) for p in b['paths']]):
            raise ValueError('Check trajectories differ beyond the declared spending rule')
        for mode, life in zip(MODES, (a, b), strict=True):
            cases[mode].append(life_case(life))
    if any([c['life_id'] for c in value] != selected for value in cases.values()):
        raise ValueError('Native Check selection is incomplete')
    return seal(dict(schema_version=1, kind='conditional_check', context_id=context_id, chain=chain,
        recommendation_id=None if opening is None else opening.get('recommendation_id'),
        holdings_snapshot_sha256=(opening or {}).get('snapshot_sha256'),
        selected=selected, paths_per_case=len(worlds), as_of=metadata['as_of'], cad_usd=metadata['cad_usd'],
        lives=[sources[name] for name in selected],
        alternatives=[dict(id=mode, cases=cases[mode]) for mode in MODES],
        source_receipts={mode:r['content_sha256'] for mode,r in receipts.items()},
        cache_hit=all(r['cache_hit'] for r in receipts.values()),
        recommendation_eligible=False, execution_authority=False))
