"""Read native Plan/Check observations without another financial calculation.

The evaluator and auditor remain shared with Optimize. This module only joins
complete batches and labels their native paths; it neither averages batch
quantiles nor substitutes a preview forecast for realized household accounting.
One personal life is yielded at a time to bound memory.
"""
import csv
import math
from pathlib import Path

from . import native_jobs
from tools.comparison.contract import seal
from tools.comparison.execution_tax import status_roster


PROFILE_FIELDS = ('surplus_pos', 'flex_shortfall_pos', 'planned_flex', 'realized_flex_plus_disc')


def monthly_paths(path, worlds, lifespans, calendar):
    """Require exactly one native row per lived month, including zero lifetimes."""
    if set(lifespans) != set(worlds):
        raise ValueError('Monthly profile lifetime roster differs')
    periods = {world: [] for world in worlds}
    if [m['month_index'] for m in calendar] != list(range(max(lifespans.values()))):
        raise ValueError('Monthly profile calendar is incomplete')
    for m in calendar:
        if m['n_alive'] != sum(n > m['month_index'] for n in lifespans.values()):
            raise ValueError('Monthly survivor count differs from native lifetimes')
    with Path(path).open(newline='') as stream:
        reader = csv.DictReader(stream)
        headers = ['seed', 'month_index', 'in_window', *PROFILE_FIELDS]
        if reader.fieldnames != headers:
            raise ValueError('Unknown monthly profile schema')
        for row in reader:
            if None in row or any(v is None for v in row.values()):
                raise ValueError('Malformed monthly profile row')
            if any(not row[key].isascii() or not row[key].isdecimal() for key in ('seed', 'month_index')):
                raise ValueError('Invalid monthly world or month')
            world, month = int(row['seed']), int(row['month_index'])
            if world not in periods or month != len(periods[world]) or month >= lifespans[world]:
                raise ValueError('Unknown, duplicated or missing monthly observation')
            date = calendar[month]
            if row['in_window'] not in ('true', 'false') or (row['in_window'] == 'true') != date['in_window']:
                raise ValueError('Monthly window differs from native calendar')
            values = {key: float(row[key]) for key in PROFILE_FIELDS}
            if any(not math.isfinite(v) or v < 0 for v in values.values()):
                raise ValueError('Invalid monthly dollar observation')
            periods[world].append(dict(month_index=month, year=date['year'], month=date['month'],
                                      in_window=date['in_window'], **values))
    if any(len(periods[world]) != lifespans[world] for world in worlds):
        raise ValueError('Incomplete native monthly observations')
    return periods


def policy_lives(destination):
    """Yield verified, full-roster life observations from a completed evaluation.

    This is a read-only cache operation: no subprocess or simulation is launched.
    Native outcome details retain explicit nulls for unexported monthly data.
    Flexible-spending profiles are separate from total consumption/services.
    """
    root, binding, inputs, completion = native_jobs.completed_policy(destination)
    for job in inputs['jobs']:
        admitted = next(j for j in binding['jobs'] if j['life'] == job['life'])
        provenance = native_jobs.rows(root/admitted['folder']/'validation.jsonl')[0]['provenance']
        paths = []
        outcome_frame = None
        for record in completion['outcomes'][job['life']]:
            batch = root/record['directory']
            row = native_jobs.rows(batch/'score.jsonl')[0]
            tax_status = status_roster(row.get('execution_tax_status'), record['world_ids'])
            outcomes = row['path_outcomes']
            frame = {k: v for k, v in outcomes.items() if k != 'paths'}
            if outcome_frame is not None and outcome_frame != frame:
                raise ValueError('Native policy reporting semantics differ across batches')
            outcome_frame = frame
            observations = {p['world_id']: p['observation'] for p in outcomes['paths']}
            lifespans = {world: o['lifespan_months'] for world, o in observations.items()}
            monthly = monthly_paths(batch/'monthly.csv', record['world_ids'], lifespans, row['monthly_profile'])
            for world in record['world_ids']:
                observation = observations[world]
                paths.append(dict(observation, world_id=world,
                    execution_tax_status=tax_status[world],
                    flexible_spending_periods=monthly[world]))
        if [p['world_id'] for p in paths] != binding['world_ids']:
            raise ValueError('Native policy observations do not cover the bound roster')
        yield seal(dict(schema_version=1, kind='conditional_policy_life_observations',
            life=job['life'], inputs_id=inputs['inputs_id'], binding_sha256=binding['content_sha256'],
            completion_sha256=completion['content_sha256'], sample_status=binding['phase'],
            policy=job['trial'], opening=job.get('opening'), opening_accounting=job.get('opening_accounting'),
            provenance=provenance, outcome_frame=outcome_frame, paths=paths,
            personal_life_probabilities=None, recommendation_eligible=False, execution_authority=False))
