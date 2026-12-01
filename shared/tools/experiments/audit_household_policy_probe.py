"""Independent arithmetic and coverage audit of the native housing probe."""
import math


def close(a, b):
    if not math.isclose(a, b, rel_tol=1e-10, abs_tol=1e-10):
        raise ValueError(f'Probe audit mismatch: {a} != {b}')


def _attainment(obs, profile, native_order):
    values = dict(zip(native_order, obs['goal_scores'], strict=True))
    for goal in profile['spending']:
        series, = [s for s in obs['goal_funding_by_year'] if s['goal'] == goal]
        if series['unit'] != 'real_usd' or series['overlapping_credit']:
            raise ValueError('Non-independent spending credit')
        funded = math.fsum(y['funded'] for y in series['years'])
        planned = math.fsum(y['planned'] for y in series['years'])
        values[goal] = min(1, funded/planned) if planned else 1
    periods = obs['housing_periods']
    if [p['month'] for p in periods] != list(range(obs['lifespan_months'])):
        raise ValueError('Incomplete housing history')
    for phase in profile['housing']:
        for goal in phase['replaces']:
            del values[goal]
        months = [p for p in periods if phase['start_month'] <= p['month'] < phase['end_month']]
        target = phase['target']['bedrooms'] * phase['target']['niceness_percentile']
        actual = []
        for month in months:
            if month['phase'] != phase['phase'] or month['home'] is None:
                raise ValueError('Missing actual housing characteristics')
            quality = month['home']['bedrooms'] * month['home']['niceness_percentile']
            actual.append(min(1, quality/target) if month['funded'] else 0)
        values[phase['goal']] = math.fsum(actual)/len(actual) if actual else 1
    return values


def audit(report):
    admission = report['admission']
    profile, design = admission['profile'], admission['design']
    if (report['essential_risk_evidence']['status'] != 'insufficient_evidence'
            or report['essential_risk_evidence']['probability_interval'] is not None
            or report['scoring_futures_generated'] != 0
            or report['preferences_approved'] is not False
            or report['estate_utility_weight'] != 0
            or report['execution_authority'] is not False
            or report['recommendation_eligible'] is not False):
        raise ValueError('Probe must not certify risk, preferences, or execution')
    weights = {g['id']: g['weight'] for g in profile['goals']}
    total_weight = math.fsum(weights.values())
    native_order = admission['native_goal_order']
    checked = 0

    def life(value):
        nonlocal checked
        obs = value['evidence']
        values = _attainment(obs, profile, native_order)
        if set(values) != set(weights) or set(values) != set(value['score']['attainment']):
            raise ValueError('Goal roster changed')
        for key, score in values.items():
            close(score, value['score']['attainment'][key])
        mean = math.fsum(values[k]*w/total_weight for k, w in weights.items())
        close(mean, value['score']['aggregate_attainment'])
        close(mean**(1-profile['rra']), value['score']['utility'])
        essentials = obs['details']['essential_periods']
        if [e['month'] for e in essentials] != list(range(obs['lifespan_months'])):
            raise ValueError('Incomplete essential history')
        if any(e['shortfall_usd'] > 0 for e in essentials) != value['essential_failure']:
            raise ValueError('Essential event changed')
        checked += 1

    expected_pairs = {(p, f) for p in design['prefix_equity_shocks'] for f in design['suffix_equity_shocks']}
    current = {(l['observed_shock'], l['future_shock']): l['outcome'] for l in report['current_lives']}
    adaptive = {(l['observed_shock'], l['future_shock']): l for l in report['adaptive_lives']}
    if len(current) != len(report['current_lives']) or set(current) != expected_pairs or len(adaptive) != len(report['adaptive_lives']):
        raise ValueError('Missing/duplicate outer worlds')
    if not set(adaptive) <= expected_pairs:
        raise ValueError('Adaptive policy introduced an undeclared world')
    unresolved = 0
    if [n['observed_shock'] for n in report['decision_nodes']] != design['prefix_equity_shocks']:
        raise ValueError('Decision nodes differ from declared histories')
    for node in report['decision_nodes']:
        prior = node['observed_shock']
        candidates = node['candidates']
        if len(candidates) != len(admission['catalogue']) + 1 or admission['incumbent_candidate_index'] != len(admission['catalogue']):
            raise ValueError('A catalogue choice was skipped')
        means, eligible = [], []
        for index, lives in enumerate(candidates):
            if len(lives) != len(design['suffix_equity_shocks']):
                raise ValueError('Candidate future was dropped')
            for future, value in zip(design['suffix_equity_shocks'], lives, strict=True):
                life(value)
                baseline = current[prior, future]
                if index == admission['incumbent_candidate_index'] and value != baseline:
                    raise ValueError('Incumbent alternative changed')
                if value['observed_prefix_sha256'] != baseline['observed_prefix_sha256']:
                    raise ValueError('Candidate rewrote lived history')
                if set(value['funding']) != set(baseline['funding']):
                    raise ValueError('Funding roster changed')
                for goal, funded in value['funding'].items():
                    original = baseline['funding'][goal]
                    if [(y['year'], y['planned']) for y in funded['years']] != [(y['year'], y['planned']) for y in original['years']]:
                        raise ValueError('Candidate changed its funding target')
            means.append(math.fsum(v['score']['utility'] for v in lives)/len(lives))
            if not any(v['essential_failure'] for v in lives):
                eligible.append(index)
        for displayed, computed in zip(node['candidate_expected_utilities'], means, strict=True):
            close(displayed, computed)
        chosen = max(eligible, key=lambda i: (means[i], -i)) if eligible else None
        if node['chosen'] != chosen:
            raise ValueError('Selection differs from the declared utility/risk rule')
        for future in design['suffix_equity_shocks']:
            if chosen is None:
                unresolved += 1
                if (prior, future) in adaptive:
                    raise ValueError('Fabricated resolution')
            else:
                row = adaptive[prior, future]
                if row['choice'] != chosen or row['outcome'] != candidates[chosen][design['suffix_equity_shocks'].index(future)]:
                    raise ValueError('Outer execution differs from the selected continuation')
    for values in (current.values(), (l['outcome'] for l in adaptive.values())):
        for value in values:
            life(value)
    total = len(expected_pairs)
    close(report['unresolved_scenario_mass'], unresolved/total)
    if report['full_life_replays'] != total*(len(admission['catalogue'])+1)+len(adaptive):
        raise ValueError('Replay count differs from complete enumeration')
    for key, values in [('current', list(current.values())), ('adaptive', [l['outcome'] for l in adaptive.values()])]:
        if len(values) != total:
            if report[key]['expected_utility'] is not None:
                raise ValueError('Renormalized unresolved futures')
        else:
            close(report[key]['expected_utility'], math.fsum(v['score']['utility'] for v in values)/total)
            close(report[key]['essential_failure_scenario_fraction'], sum(v['essential_failure'] for v in values)/total)
    return dict(status='passed', lives_checked=checked, goal_arithmetic='independently_recomputed',
                selection='recomputed', complete_scenario_coverage=True, execution_authority=False)
