"""Shared native-export reconciliation; no simulation or preference ranking.

Audit a complete standalone policy export against its declared world roster,
or a paired export before the original frozen adapter/analysis. Neither mode
changes its producer, grants publication authority, or selects a preference.
"""
import argparse
import csv
from datetime import date
import hashlib
import json
import math
from pathlib import Path

from .contract import digest, finite, validate_outcome
from .execution_tax import status_roster
from .native import (SCOPE, check_resource_accounting, seed_digest,
                     reference_declaration, check_reference_completion)
from .study import read_sealed, write
from tools.experiments.goal_distributions import load_sample


def sha(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(chunk)
    return h.hexdigest()


def output_rows(path):
    """Native policy output is one JSON object; paired output is JSONL."""
    source = Path(path).read_text()
    try:
        result = [json.loads(source)]
    except json.JSONDecodeError:
        result = [json.loads(line) for line in source.splitlines() if line.strip()]
    if not result or any(not isinstance(row, dict) for row in result):
        raise ValueError('Native output must contain JSON objects')
    return result


def selected_validation(rows, ids):
    result = {}
    for row in rows:
        opening = row['opening_trade']
        arm = opening['id']
        if arm not in ids:
            continue
        if arm in result:
            raise ValueError('duplicate selected validation arm')
        if opening != row['provenance']['decision']['opening_trade']:
            raise ValueError('validation opening differs from provenance')
        if (row.get('kind') != 'conditional_comparison_validation'
                or row.get('worlds_generated') != 0
                or row.get('execution_authority') is not False):
            raise ValueError('zero-world validation receipt required')
        reference_declaration(row['provenance'])
        result[arm] = row
    if set(result) != set(ids):
        raise ValueError('missing selected validation arm')
    return result


def indexed(rows, key):
    result = {}
    for row in rows:
        value = row[key]
        if type(value) is not int or not 0 <= value < 2**64 or value in result:
            raise ValueError('invalid or duplicate native world')
        result[value] = row
    return result


def close_money(a, b, label):
    finite(a, label, lower=-math.inf)
    finite(b, label, lower=-math.inf)
    if not math.isclose(a, b, rel_tol=1e-10, abs_tol=.01):
        raise ValueError(label + ' does not reconcile')


def audit_goal_years(observation, goals, evaluation_date):
    """Optional native annual evidence, preserving nonmonetary goal units."""
    records = observation.get('goal_funding_by_year')
    if records is None:
        return
    if not isinstance(records, list) or [r['goal'] for r in records] != goals:
        raise ValueError('Annual goal evidence has a different goal roster')
    origin = date.fromisoformat(evaluation_date)
    months = observation['lifespan_months']
    final_year = origin.year + (origin.month-1+months-1)//12 if months else None
    for record, funded in zip(records, observation['goal_funded_usd'], strict=True):
        if (record['unit'] not in ('real_usd', 'housing_outcome')
                or type(record['overlapping_credit']) is not bool):
            raise ValueError('Unknown annual goal funding units')
        rows = record['years']
        years = [r['year'] for r in rows]
        if (years != sorted(set(years))
                or any(type(y) is not int or final_year is None or not origin.year <= y <= final_year for y in years)):
            raise ValueError('Annual goal evidence is outside the lived calendar')
        for row in rows:
            finite(row['funded'], 'native annual funding')
            finite(row['planned'], 'native annual demand')
        close_money(math.fsum(r['funded'] for r in rows), funded, 'Annual goal funding')


def audit_outcomes(row, csv_path, sample, worlds, goals, discount_rate):
    """One reconciliation for native planning and opening-trade outcomes."""
    check_reference_completion(row, sample.receipt)
    with csv_path.open(newline='') as csv_stream:
        csv_rows = {int(r['seed']): r for r in csv.DictReader(csv_stream)}
    per_path = indexed(row['per_path'], 'seed')
    resources = row['household_resources']
    check_resource_accounting(resources, sample.receipt)
    observations = indexed(resources['paths'], 'world_id')
    rho = resources['time_preference']
    finite(rho, 'discount rate')
    if rho != discount_rate:
        raise ValueError('discount rate differs from validation')
    if sorted(per_path) != worlds or sorted(observations) != worlds or sample.seeds != worlds:
        raise ValueError('native/CSV world roster differs from design')
    order = [g['id'] for g in row['goal_scorecard']]
    if len(order) != len(goals) or set(order) != set(goals):
        raise ValueError('native goal order/coverage differs')
    for i, world in enumerate(worlds):
        p = per_path[world]
        path = observations[world]
        o = path['observation']
        audit_goal_years(o, order, resources.get('worlds', {}).get('evaluation_date'))
        if path['seed'] != world:
            raise ValueError('resource seed differs from world identity')
        months = o['lifespan_months']
        if (type(months) is not int or months < 0
                or p['lifespan_months'] != months or sample.lifespans[i] != months):
            raise ValueError('native/CSV lifetimes differ')
        close_money(p['terminal_wealth'], float(csv_rows[world]['terminal_wealth']), 'native/CSV terminal wealth')
        close_money(o['estate_pv_usd'], p['terminal_wealth'] * math.exp(-rho * months / 12), 'discounted estate')
        close_money(o['resources_usd'], o['spending_pv_usd'] + o['estate_pv_usd'], 'total resources')
        close_money(o['essential_shortfall_usd'], p['essential_shortfall'], 'native essential shortfall')
        close_money(o['essential_shortfall_usd'], sample.essentials[i], 'CSV essential shortfall')
        values = dict(zip(order, o['goal_scores'], strict=True))
        # These are redundant exports of the SAME f64 result. The
        # native CSV writer uses round-trip formatting; this is not
        # the comparison of separately executed platforms or models.
        if any(values[g] != sample.vectors[i][j] for j, g in enumerate(goals)):
            raise ValueError('same-run native/CSV goal score differs')


def audit(directory, design, validation_rows):
    directory = Path(directory)
    ids = [design['reference'], design['candidate']]
    if len(set(ids)) != 2:
        raise ValueError('two distinct decisions required')
    validations = selected_validation(validation_rows, ids)
    worlds = design['world_ids']
    if (len(worlds) < 2 or len(set(worlds)) != len(worlds)
            or any(type(w) is not int or not 0 <= w < 2**64 for w in worlds)):
        raise ValueError('distinct uint64 study worlds required')
    worlds = sorted(worlds)
    goals = [g['id'] for g in design['goals']]
    checked = {}
    inputs = {'score.jsonl': sha(directory / 'score.jsonl')}
    with (directory / 'score.jsonl').open() as stream:
        for line in stream:
            if not line.strip():
                continue
            row = json.loads(line)
            arm = row['opening_trade']['id']
            if arm not in ids:
                continue
            if arm in checked:
                raise ValueError('duplicate selected output arm')
            csv_path = directory / f'scores.{arm}.csv'
            sample = load_sample(csv_path, goals)
            validation = validations[arm]
            if row['opening_trade'] != sample.receipt['decision']['opening_trade']:
                raise ValueError('output opening differs from CSV receipt')
            # Retained-score metadata is added after the zero-world receipt.
            for key in ('binding', 'compatibility', 'decision', 'engine', 'household', 'futures', 'scoring'):
                if sample.receipt[key] != validation['provenance'][key]:
                    raise ValueError('completed receipt differs from validation: ' + key)
            inputs[csv_path.name] = sha(csv_path)
            receipt_path = Path(str(csv_path) + '.provenance.json')
            inputs[receipt_path.name] = sha(receipt_path)
            audit_outcomes(row, csv_path, sample, worlds, goals, validation['discount_rate'])
            checked[arm] = len(worlds)
    if set(checked) != set(ids):
        raise ValueError('missing selected output arm')
    # Reject files changed while auditing instead of certifying a mixed read.
    if any(sha(directory / name) != value for name, value in inputs.items()):
        raise ValueError('native artifact changed during audit')
    return dict(schema_version=1, kind='native_export_supplemental_audit', status='pass',
                design_sha256=digest(design), validation_rows_sha256=digest(validation_rows),
                auditor_sha256=sha(Path(__file__)), files_sha256=inputs, arms=checked,
                checks=['distinct validation arms', 'opening/provenance agreement',
                        'native/CSV world and lifetime agreement', 'terminal wealth and discounted estate',
                        'resource and essential reconciliation', 'exact same-run goal scores'],
                ranking_performed=False, execution_authority=False,
                scope='Supplemental integrity checks only. Original frozen adapter must still verify full identities, accounting and outcome contract before original frozen analysis.')


def policy_validation(validation, worlds, *, opening_trade=None):
    """Verify one native trajectory, optionally with an explicitly bound basket."""
    kind = 'conditional_policy_validation' if opening_trade is None else 'conditional_comparison_validation'
    if (validation.get('kind') != kind
            or validation.get('worlds_generated') != 0
            or validation.get('execution_authority') is not False
            or validation.get('opening_trade') != opening_trade):
        raise ValueError('zero-world native policy validation required')
    if (len(worlds) < 2 or any(type(w) is not int or not 0 <= w < 2**64 for w in worlds)
            or worlds != sorted(set(worlds))):
        raise ValueError('ordered distinct uint64 policy worlds required')
    expected = validation['provenance']
    reference_declaration(expected)
    params = expected['decision']['params']
    if (expected['decision']['strategy'] != 'conditional-plan'
            or expected['decision'].get('opening_trade') != opening_trade
            or params.get('schema_version') != 2
            or not isinstance(params.get('accounting'), dict)
            or not isinstance(params.get('own_source'), dict)
            or expected['binding'].get('household_accounting') != params['accounting']):
        raise ValueError('source-bound nominal planning policy required')
    if (expected['futures'].get('seed_count') != len(worlds)
            or expected['futures'].get('seed_digest') != seed_digest(worlds)):
        raise ValueError('policy preflight differs from requested worlds')
    return expected


def audit_policy(directory, validation, worlds, *, opening_trade=None):
    """Read one complete native Plan/Check export against its zero-world receipt.

    No comparison arm, economic ranking or publication authority is invented.
    The producer's nominal accounting and retained-score identities remain the
    authority; opening comparisons use exactly the same outcome reconciliation.
    """
    expected = policy_validation(validation, worlds, opening_trade=opening_trade)
    params = expected['decision']['params']
    root = Path(directory)
    names = ['score.jsonl', 'scores.csv', 'scores.csv.provenance.json']
    hashes = {n: sha(root/n) for n in names}
    rows = output_rows(root/'score.jsonl')
    if len(rows) != 1:
        raise ValueError('exactly one native policy output required')
    row = rows[0]
    status_roster(row.get('execution_tax_status'), worlds)
    goals = list(expected['compatibility']['goals'])
    sample = load_sample(root/'scores.csv', goals)
    for key in ('binding', 'compatibility', 'decision', 'engine', 'household', 'futures', 'scoring'):
        if sample.receipt[key] != expected[key]:
            raise ValueError('completed policy differs from validation: '+key)
    resource = row['household_resources']
    if (row.get('opening_trade') != opening_trade
            or row.get('household_accounting') != params['accounting']
            or resource.get('worlds') != expected['compatibility']['worlds']
            or resource.get('scope') != SCOPE or validation.get('accounting_scope') != SCOPE
            or resource.get('numeraire') != 'real_usd'
            or resource.get('execution_authority') is not False
            or resource.get('gamma') != validation.get('relative_risk_aversion')
            or validation.get('discount_rate') != 0):
        raise ValueError('completed policy resource contract differs from validation')
    order = [goal['id'] for goal in row['goal_scorecard']]
    for path in resource['paths']:
        o = path['observation']
        validate_outcome(dict(world_id=path['world_id'], lifespan_months=o['lifespan_months'],
            spending_pv_usd=o['spending_pv_usd'], estate_pv_usd=o['estate_pv_usd'],
            essential_shortfall_usd=o['essential_shortfall_usd'],
            goal_scores=dict(zip(order, o['goal_scores'], strict=True)),
            goal_funded_usd=dict(zip(order, o['goal_funded_usd'], strict=True)),
            details=o['details']), goals, validation['discount_rate'])
    finite(validation['relative_risk_aversion'], 'native policy risk aversion')
    audit_outcomes(row, root/'scores.csv', sample, worlds, goals, validation['discount_rate'])
    if any(sha(root/n) != value for n, value in hashes.items()):
        raise ValueError('native policy artifact changed during audit')
    return dict(schema_version=1, kind='native_policy_export_audit', status='pass',
                validation_sha256=digest(validation), world_ids=worlds,
                auditor_sha256=sha(Path(__file__)), files_sha256=hashes,
                ranking_performed=False, recommendation_eligible=False, execution_authority=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('directory', 'validation', 'output'):
        parser.add_argument('--' + name, type=Path, required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--design', type=Path, help='Frozen paired-comparison design')
    mode.add_argument('--policy-worlds', type=Path,
                      help='JSON array of the previously requested standalone policy world IDs')
    args = parser.parse_args()
    rows = [json.loads(line) for line in args.validation.read_text().splitlines() if line.strip()]
    if args.policy_worlds is not None:
        if len(rows) != 1:
            raise ValueError('exactly one standalone policy validation receipt required')
        worlds = json.loads(args.policy_worlds.read_text())
        if not isinstance(worlds, list):
            raise ValueError('policy worlds must be a JSON array')
        result = audit_policy(args.directory, rows[0], worlds)
    else:
        result = audit(args.directory, read_sealed(args.design), rows)
    write(args.output, result)
    print('Native export audit passed; no ranking performed.')


if __name__ == '__main__':
    main()
