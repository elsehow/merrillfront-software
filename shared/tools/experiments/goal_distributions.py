"""Offline ordinal distribution diagnostics; never a trade selection rule.

Tuples are compared directly in declared priority order. No rank is averaged,
and no distance between tuples is interpreted as utility. See the study README.
The computation uses only the standard library.
"""
from bisect import bisect_left, bisect_right
from collections import Counter
import csv
from dataclasses import dataclass
import hashlib
import json
import math
from pathlib import Path
import re


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


@dataclass
class Sample:
    seeds: list
    vectors: list
    essentials: list
    lifespans: list
    receipt: dict


def load_sample(path, goals):
    """Accept only bound native score exports, with complete declared goals."""
    path = Path(path)
    receipt = json.loads(Path(str(path) + '.provenance.json').read_text())
    if receipt.get('schema_version') != 1:
        raise ValueError('unsupported provenance schema')
    for key in ('binding', 'compatibility', 'decision', 'engine', 'household',
                'futures', 'scoring', 'retained_scores'):
        if not isinstance(receipt.get(key), dict) or not receipt[key]:
            raise ValueError(f'missing provenance: {key}')
    for section, key in (('engine', 'executable_sha256'),
                         ('household', 'inputs_sha256'),
                         ('retained_scores', 'sha256')):
        if not re.fullmatch('[0-9a-f]{64}', str(receipt[section].get(key, ''))):
            raise ValueError(f'missing content identity: {section}/{key}')
    if sha256(path) != receipt['retained_scores']['sha256']:
        raise ValueError('CSV does not match receipt hash')
    for key in ('worlds', 'scoring', 'goals'):
        if not receipt['compatibility'].get(key):
            raise ValueError(f'missing compatibility/{key}')
    if not goals or len(set(goals)) != len(goals):
        raise ValueError('priority list must contain unique goals')
    if set(goals) != set(receipt['compatibility']['goals']):
        raise ValueError('priority list must cover exactly the native goals')
    rows = {}
    with path.open(newline='') as source:
        reader = csv.DictReader(source)
        headers = reader.fieldnames or []
        if len(headers) != len(set(headers)):
            raise ValueError('duplicate CSV header')
        required = {*goals, 'seed', 'essential_shortfall', 'lifespan_months'}
        if not required.issubset(headers):
            raise ValueError('missing CSV columns')
        for row in reader:
            if None in row or any(value is None for value in row.values()):
                raise ValueError('malformed CSV row')
            seed_text = row['seed']
            if not re.fullmatch('[0-9]+', seed_text):
                raise ValueError('seed must be an unsigned integer')
            seed = int(seed_text)
            if seed > 2**64 - 1 or seed in rows:
                raise ValueError('invalid or duplicate seed')
            vector = tuple(float(row[g]) for g in goals)
            if any(not math.isfinite(v) or not 0 <= v <= 1 for v in vector):
                raise ValueError('goal scores must be finite and in [0,1]')
            essentials = float(row['essential_shortfall'])
            lifespan = float(row['lifespan_months'])
            if any(not math.isfinite(v) or v < 0 for v in (essentials, lifespan)):
                raise ValueError('invalid essential shortfall or lifespan')
            rows[seed] = (vector, essentials, lifespan)
    if len(rows) < 2 or receipt['futures'].get('seed_count') != len(rows):
        raise ValueError('insufficient paths or receipt path count mismatch')
    seeds = sorted(rows)
    return Sample(seeds, [rows[s][0] for s in seeds],
                  [rows[s][1] for s in seeds], [rows[s][2] for s in seeds], receipt)


def check_pair(candidate, reference):
    if candidate.seeds != reference.seeds:
        raise ValueError('paired seeds differ')
    if candidate.lifespans != reference.lifespans:
        raise ValueError('paired lifecycle realizations differ')
    # Intentionally stricter than the app's general comparison protocol:
    # this experiment only varies the opening intervention, under one policy.
    for key in ('binding', 'compatibility', 'engine', 'household', 'futures', 'scoring'):
        if candidate.receipt[key] != reference.receipt[key]:
            raise ValueError(f'incompatible provenance: {key}')
    decisions = []
    for sample in (candidate, reference):
        decision = dict(sample.receipt['decision'])
        opening = decision.pop('opening_trade', None)
        if not isinstance(opening, dict) or not re.fullmatch(
                '[0-9a-f]{64}', str(opening.get('intervention_sha256', ''))):
            raise ValueError('missing opening intervention identity')
        if 'strategy' not in decision or 'params' not in decision:
            raise ValueError('missing continuation policy')
        decisions.append(decision)
    if decisions[0] != decisions[1]:
        raise ValueError('continuation policies differ')


def empirical_relation(deltas):
    deltas = list(deltas)
    positive = any(d > 0 for d in deltas)
    negative = any(d < 0 for d in deltas)
    if positive and negative:
        return 'crossing'
    if positive:
        return 'candidate_dominates'
    if negative:
        return 'reference_dominates'
    return 'identical_on_sample'


def tail_comparison(candidate, reference, alpha_cdf):
    """All upper sets of the fixed finite (binary64) lexicographic domain.

    At every pooled cutoff compute both >= and >; ties are never jittered.
    Add domain endpoints so unobserved tails cannot disappear from the test.
    DKW is uniform across thresholds; a union bound across the two arms (and
    the caller's other comparisons) permits arbitrary dependence between arms.
    """
    if not candidate or len(candidate) != len(reference) or not 0 < alpha_cdf < 1:
        raise ValueError('invalid samples or confidence budget')
    dimensions = len(candidate[0])
    if dimensions == 0 or any(len(v) != dimensions or any(
            not math.isfinite(x) or not 0 <= x <= 1 for x in v)
            for v in [*candidate, *reference]):
        raise ValueError('inconsistent or invalid goal vectors')
    n = len(candidate)
    a, b = sorted(candidate), sorted(reference)
    minimum, maximum = (0.0,) * dimensions, (1.0,) * dimensions
    epsilon = min(1.0, math.sqrt(math.log(2 / alpha_cdf) / (2 * n)))
    points = []
    for cutoff in sorted(set(a + b + [minimum, maximum])):
        for operator, bisect in (('>=', bisect_left), ('>', bisect_right)):
            ca, cb = n - bisect(a, cutoff), n - bisect(b, cutoff)
            sa, sb = ca / n, cb / n
            lower = max(0, sa - epsilon) - min(1, sb + epsilon)
            upper = min(1, sa + epsilon) - max(0, sb - epsilon)
            if (cutoff == minimum and operator == '>=') or (
                    cutoff == maximum and operator == '>'):
                lower = upper = 0.0  # Known from the score domain, not the sample.
            points.append(dict(cutoff=cutoff, operator=operator,
                               candidate_tail=sa, reference_tail=sb,
                               delta=(ca - cb) / n, lower=lower, upper=upper))
    lows = [p['lower'] for p in points]
    highs = [p['upper'] for p in points]
    if min(lows) >= 0 and max(lows) > 0:
        signal = 'candidate_dominance_supported'
    elif max(highs) <= 0 and min(highs) < 0:
        signal = 'reference_dominance_supported'
    elif max(lows) > 0 and min(highs) < 0:
        signal = 'crossing_supported'
    else:
        signal = 'unresolved'
    return dict(empirical=empirical_relation(p['delta'] for p in points),
                band_signal=signal, paths=n, epsilon_per_arm=epsilon,
                worst_tail=min(points, key=lambda p: p['delta']),
                best_tail=max(points, key=lambda p: p['delta']), points=points)


def zero_event_upper(n, alpha):
    """Exact one-sided binomial upper bound, only for zero observed events."""
    if n < 1 or not 0 < alpha < 1:
        raise ValueError('invalid zero-event confidence inputs')
    return -math.expm1(math.log(alpha) / n)


def paired_diagnostics(candidate, reference, goals, alpha_event, essential_tolerance):
    n = len(candidate.seeds)
    counts = Counter(lex_better=0, lex_worse=0, lex_equal=0,
                     any_goal_better=0, any_goal_worse=0,
                     essentials_worse=0, candidate_essential_breaches=0,
                     reference_essential_breaches=0)
    first = {g: Counter(better=0, worse=0) for g in goals}
    witnesses = {'lex_worse': [], 'lex_better_but_some_goal_worse': []}
    for i, (a, b) in enumerate(zip(candidate.vectors, reference.vectors)):
        counts['lex_better' if a > b else 'lex_worse' if a < b else 'lex_equal'] += 1
        better, worse = any(x > y for x, y in zip(a, b)), any(x < y for x, y in zip(a, b))
        counts['any_goal_better'] += better
        counts['any_goal_worse'] += worse
        counts['essentials_worse'] += candidate.essentials[i] - reference.essentials[i] > essential_tolerance
        counts['candidate_essential_breaches'] += candidate.essentials[i] > essential_tolerance
        counts['reference_essential_breaches'] += reference.essentials[i] > essential_tolerance
        for g, x, y in zip(goals, a, b):
            if x != y:
                first[g]['better' if x > y else 'worse'] += 1
                break
        category = 'lex_worse' if a < b else 'lex_better_but_some_goal_worse' if a > b and worse else None
        if category and len(witnesses[category]) < 3:
            witnesses[category].append(dict(seed=candidate.seeds[i], candidate=a, reference=b))
    return dict(counts=dict(counts), first_different_goal=first, witnesses=witnesses,
                zero_observed_event_upper={key: zero_event_upper(n, alpha_event)
                    for key in ('any_goal_worse', 'essentials_worse') if counts[key] == 0})


def compare(candidate, reference, goals, alpha_cdf, alpha_event,
            rounding_digits=(12, 10, 8, 6), essential_tolerance=0.01):
    check_pair(candidate, reference)
    joint = tail_comparison(candidate.vectors, reference.vectors, alpha_cdf)
    marginals = {}
    for i, goal in enumerate(goals):
        a = [(v[i],) for v in candidate.vectors]
        b = [(v[i],) for v in reference.vectors]
        curve = tail_comparison(a, b, alpha_cdf)
        curve.update(mean_delta=math.fsum(x[0] - y[0] for x, y in zip(a, b)) / len(a),
                     improved=sum(x > y for x, y in zip(a, b)),
                     worsened=sum(x < y for x, y in zip(a, b)),
                     largest_loss=max(0., max(y[0] - x[0] for x, y in zip(a, b))),
                     largest_gain=max(0., max(x[0] - y[0] for x, y in zip(a, b))))
        marginals[goal] = curve
    sensitivity = {}
    for digits in rounding_digits:
        a = [tuple(round(x, digits) for x in v) for v in candidate.vectors]
        b = [tuple(round(x, digits) for x in v) for v in reference.vectors]
        curve = tail_comparison(a, b, alpha_cdf)
        sensitivity[str(digits)] = dict(empirical=curve['empirical'],
            lex_better=sum(x > y for x, y in zip(a, b)),
            lex_worse=sum(x < y for x, y in zip(a, b)),
            paired_order_changes_including_ties=sum(((x > y) - (x < y)) != ((u > v) - (u < v))
                for x, y, u, v in zip(a, b, candidate.vectors, reference.vectors)),
            worst_tail_delta=curve['worst_tail']['delta'],
            best_tail_delta=curve['best_tail']['delta'])
    return dict(diagnostic_only=True, joint=joint, marginals=marginals,
                paired=paired_diagnostics(candidate, reference, goals, alpha_event, essential_tolerance),
                rounding_sensitivity=sensitivity)
