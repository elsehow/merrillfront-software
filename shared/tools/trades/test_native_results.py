"""Native result transport; synthetic observations, no financial recomputation."""
import csv
import json
from copy import deepcopy

import pytest

from . import native_jobs, native_results
from .test_native_tax_evidence import inherited_loss


def profile(path, rows):
    with path.open('w', newline='') as stream:
        writer = csv.writer(stream)
        writer.writerow(['seed', 'month_index', 'in_window', *native_results.PROFILE_FIELDS])
        writer.writerows(rows)


def calendar(counts):
    return [dict(month_index=m, year=2026, month=m+1, in_window=False, n_alive=n)
            for m, n in enumerate(counts)]


def test_monthly_rows_preserve_dollars_and_shorter_lives(tmp_path):
    path = tmp_path/'monthly.csv'
    rows = [[991,0,'false',0,2,10,8], [991,1,'false',7,0,10,17], [992,0,'false',0,0,10,10]]
    profile(path, rows)
    result = native_results.monthly_paths(path, [991,992,993], {991:2,992:1,993:0}, calendar([2,1]))
    assert result[993] == []
    assert result[991][1]['realized_flex_plus_disc'] == 17
    assert result[992][0]['year'] == 2026
    # Missing and duplicated months, unknown worlds, non-finite dollars and
    # incorrectly populated deceased months cannot appear as cached chart data.
    for bad in [rows[:-1], [rows[0], *rows], [*rows, [993,0,'false',0,0,10,10]],
                [*rows, [994,0,'false',0,0,10,10]],
                [[991,0,'false',0,0,10,'nan'], *rows[1:]],
                [[991,1,'false',0,0,10,10], *rows[1:]],
                [[991,0,'true',0,0,10,10], *rows[1:]]]:
        profile(path, bad)
        with pytest.raises(ValueError):
            native_results.monthly_paths(path, [991,992,993], {991:2,992:1,993:0}, calendar([2,1]))
    profile(path, rows)
    with pytest.raises(ValueError, match='survivor'):
        native_results.monthly_paths(path, [991,992,993], {991:2,992:1,993:0}, calendar([3,1]))


def test_life_reader_joins_unequal_batches_without_averaging_or_simulating(tmp_path, monkeypatch):
    worlds = [991,992,993,994,995]
    records = []
    for i, batch_worlds in enumerate([worlds[:2], worlds[2:]]):
        root = tmp_path/f'batch-{i}'
        root.mkdir()
        observation = dict(resources_usd=100, spending_pv_usd=20, estate_pv_usd=80,
            lifespan_months=1, essential_shortfall_usd=0, goal_scores=[.5], goal_funded_usd=[20],
            goal_funding_by_year=[dict(goal='travel',unit='real_usd',overlapping_credit=False,
                                      years=[dict(year=2026,funded=20,planned=40)])],
            details=dict(spending_periods=None, goal_periods=None, essential_periods=None, tax_periods=None))
        row = dict(goal_scorecard=[dict(id='travel', priority=1, mean=.5)],
            monthly_profile=calendar([len(batch_worlds)]),
            execution_tax_status=[dict(seed=w, unresolved_inherited_losses=[],
                canadian_finalization=dict(mode='window_evidence_only', open_sale_windows=0,
                    closed_unresolved_sales=0, unbound_opening_sales=0)) for w in batch_worlds],
            household_resources=dict(numeraire='real_usd', paths=[dict(world_id=w, observation=observation) for w in batch_worlds]))
        row['execution_tax_status'][0]['unresolved_inherited_losses'] = [inherited_loss()]
        (root/'score.jsonl').write_text(json.dumps(row, indent=2))
        profile(root/'monthly.csv', [[w,0,'false',0,0,10,w] for w in batch_worlds])
        records.append(dict(directory=root.name, world_ids=batch_worlds))
    (tmp_path/'validation.jsonl').write_text(json.dumps(dict(provenance=dict(engine='synthetic'))))
    binding = dict(world_ids=worlds, phase='synthetic', content_sha256='bound',
                   jobs=[dict(life='a', folder='.')])
    inputs = dict(inputs_id='inputs', jobs=[dict(life='a', trial=dict(strategy='conditional-plan'))])
    completion = dict(content_sha256='completed', outcomes=dict(a=records))
    # The shared completion auditor is tested against the actual native engine
    # in conditional_nominal_accounting. This test isolates transport semantics.
    monkeypatch.setattr(native_jobs, 'completed_policy', lambda _: (tmp_path,binding,inputs,completion))
    def forbidden(*args): raise AssertionError('A cache read must not simulate')
    monkeypatch.setattr(native_jobs, 'invoke', forbidden)
    result, = native_results.policy_lives(tmp_path)
    assert [p['world_id'] for p in result['paths']] == worlds
    assert result['paths'][0]['goal_scores'] == dict(travel=.5)
    assert result['goals'][0]['funding_unit'] == 'real_usd'
    assert result['goals'][0]['overlapping_credit'] is False
    assert result['paths'][0]['goal_funding_by_year'][0]['years'][0]['funded'] == 20
    assert result['paths'][-1]['flexible_spending_periods'][0]['realized_flex_plus_disc'] == 995
    assert result['paths'][0]['details']['essential_periods'] is None
    assert result['execution_authority'] is False and result['recommendation_eligible'] is False
    assert result['paths'][0]['execution_tax_status']['seed'] == worlds[0]
    assert result['paths'][0]['execution_tax_status']['unresolved_inherited_losses'] == [inherited_loss()]
    score = tmp_path/'batch-0'/'score.jsonl'
    original = json.loads(score.read_text())
    for bad in (None, [], [original['execution_tax_status'][0]]*2):
        score.write_text(json.dumps(dict(original, execution_tax_status=bad)))
        with pytest.raises(ValueError, match='tax status'):
            list(native_results.policy_lives(tmp_path))
    score.write_text(json.dumps(original))
    missing = deepcopy(completion)
    missing['outcomes']['a'].pop()
    monkeypatch.setattr(native_jobs, 'completed_policy', lambda _: (tmp_path,binding,inputs,missing))
    with pytest.raises(ValueError, match='roster'):
        list(native_results.policy_lives(tmp_path))
