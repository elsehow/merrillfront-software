"""Plan display measurements from retained native opening trajectories.

No allocation selection, utility calculation or simulation. The native scorer
and shared auditor own the outcomes; this module only aggregates their declared
observations for each personal life, keeping unavailable detail explicit.
"""
from datetime import date
import math
from pathlib import Path
from statistics import fmean

from tools.comparison import batches, native_audit
from tools.comparison.contract import digest, seal
from tools.comparison.study import read_sealed
from tools.runs.native_check import annual_essentials
from tools.runs import native_reference
from tools.trades import native_jobs


def summarize(rows, worlds):
    paths = []
    goals = None
    units = None
    funded, planned = 0., 0.
    complete_funding = True
    for row in rows:
        current = [{k:g[k] for k in ('id', 'priority')} for g in row['goal_scorecard']]
        if goals is not None and goals != current:
            raise ValueError('Native Plan goal definitions differ across batches')
        goals = current
        origin = date.fromisoformat(row['household_resources']['worlds']['evaluation_date'])
        for path in row['household_resources']['paths']:
            observation = path['observation']
            months = observation['lifespan_months']
            calendar = [dict(year=origin.year+(origin.month-1+m)//12,
                             month=(origin.month-1+m)%12+1) for m in range(months)]
            paths.append(dict(observation, world_id=path['world_id'], flexible_spending_periods=calendar))
            annual = observation.get('goal_funding_by_year')
            if annual is None:
                complete_funding = False
                continue
            metadata = [dict(id=g['goal'], unit=g['unit'], overlapping_credit=g['overlapping_credit']) for g in annual]
            if units is not None and units != metadata:
                raise ValueError('Native Plan funding units differ across paths')
            if [g['id'] for g in metadata] != [g['id'] for g in goals]:
                raise ValueError('Native Plan funding roster differs from its goals')
            units = metadata
            for goal in annual:
                if goal['unit'] == 'real_usd' and not goal['overlapping_credit']:
                    funded += math.fsum(y['funded'] for y in goal['years'])
                    planned += math.fsum(y['planned'] for y in goal['years'])
    if not paths or [p['world_id'] for p in paths] != worlds:
        raise ValueError('Native Plan observations do not cover the complete bound roster')
    essentials = annual_essentials(paths)
    return dict(
        ess=None if essentials is None else 100*essentials['paths_with_year_above_threshold']/len(paths),
        goal=100*funded/planned if complete_funding and planned > 0 else None,
        goal_statistic='funded_over_planned_nonoverlapping_cash_goals',
        essentials=essentials, paths=len(paths),
        goals=[dict(g, mean_score=fmean(p['goal_scores'][i] for p in paths),
                    funding=None if units is None else units[i]) for i,g in enumerate(goals)],
        detail=None, unavailable_details=['gift_per_child', 'housing_choice_probabilities'])


def from_case(case, candidate, *, require_reference=False):
    """Read a completed, already selected native case; never choose from outcomes.

    Re-audit raw native observations against their original zero-world receipts
    before using details that are not included in the paired comparison packet.
    """
    root, binding, inputs, completion = case
    root = Path(root)
    actual_root, actual_binding, actual_inputs = native_jobs.bound(root)
    if actual_root != root.resolve() or actual_binding != binding or actual_inputs != inputs:
        raise ValueError('Native Plan case differs from the bound recommendation evidence')
    if read_sealed(root/'outcomes.json') != completion:
        raise ValueError('Native Plan completion changed after recommendation validation')
    if (completion.get('kind') != 'selected_life_joint_outcomes'
            or completion.get('binding_sha256') != binding['content_sha256']
            or completion.get('inputs_id') != inputs['inputs_id']
            or set(completion['outcomes']) != set(inputs['selected'])
            or candidate not in {c['id'] for c in inputs['request']['candidates']}):
        raise ValueError('Complete selected-basket native outcomes required')
    output = {}
    for job, record in zip(inputs['jobs'], binding['jobs'], strict=True):
        if job['life'] != record['life']:
            raise ValueError('Native Plan life differs from its bound job')
        folder = root/record['folder']
        validation = native_jobs.rows(folder/'validation.jsonl')
        # Every comparison shares one reference. If that reference was retained,
        # any declared pair carries its exact same opening trajectory.
        label = candidate if candidate != inputs['reference'] else min(record['designs'])
        design = record['designs'][label]
        selected_rows, audits, completed = [], [], []
        retained_reference = None
        for index, worlds in enumerate(binding['batches']):
            directory = folder/f'batch-{index:04d}'
            admitted = native_jobs.rows(directory/'validation.jsonl')
            native_jobs.validate_job(admitted, inputs, worlds, job)
            for a,b in zip(admitted,validation,strict=True):
                batches.compatible_receipt(a['provenance'],b['provenance'])
            audit = native_audit.audit(directory,dict(design,world_ids=worlds),admitted)
            rows = [r for r in native_jobs.rows(directory/'score.jsonl') if r['opening_trade']['id']==candidate]
            if len(rows) != 1:
                raise ValueError('Native Plan needs exactly the selected basket in each batch')
            captured = native_reference.retained(directory, rows[0].get('accounted_reference'),
                                                  required=require_reference)
            if captured is not None:
                if retained_reference is not None and any(
                        captured[k] != retained_reference[k]
                        for k in ('input_sha256', 'observation_sha256', 'months')):
                    raise ValueError('Native Plan batches changed their captured reference')
                if retained_reference is None:
                    retained_reference = captured
            selected_rows.extend(rows)
            audits.append(digest(audit))
            completed.append((directory,worlds))
        packet = batches.assemble(design,validation,completed,joint=True)
        status = {'synthetic':'synthetic','exploration':'previously_examined','confirmation':'fresh_fixed_design'}[binding['phase']]
        packet = seal(dict(packet,sample_status=status))
        artifact = completion['outcomes'][job['life']][label]
        path = (root/artifact['path']).resolve()
        if (not path.is_relative_to(folder.resolve()) or read_sealed(path) != packet
                or packet['content_sha256'] != artifact['content_sha256']):
            raise ValueError('Native Plan observations differ from the validated comparison packet')
        output[job['life']] = dict(summarize(selected_rows,binding['world_ids']),
            evidence=dict(kind='native_opening_trajectories',candidate_id=candidate,
                          binding_sha256=binding['content_sha256'], sample_status=binding['phase'],
                          audits=audits))
        if retained_reference is not None:
            output[job['life']]['evidence']['accounted_reference'] = retained_reference
    return output
