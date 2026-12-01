"""Housing trace survives the actual paired export; synthetic observations only."""
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from tools.comparison import native
from tools.comparison.contract import seal


class HousingQualityExport(unittest.TestCase):
    def test_native_export_preserves_housing_trace_and_legacy_absence(self):
        provenance = {k: 'a'*64 for k in ('engine', 'household', 'worlds', 'scoring', 'accounting', 'decision', 'source')}
        goals = [dict(id='family_grade_r1', label='Old housing grade', score_definition='binary'),
                 dict(id='travel', label='Travel funding', score_definition='cost coverage')]
        design = dict(reference='a', candidate='b', world_ids=[991, 992], goals=goals)
        template = seal(dict(schema_version=1, kind='paired_plan_outcomes', sample_status='synthetic',
            accounting=dict(numeraire='real_usd', discount_rate=0, scope=native.SCOPE, resource_definition='discounted_consumption_gifts_plus_post_tax_estate_v1'), goals=goals,
            arms=[dict(id=a, label=a, provenance=provenance, outcomes=[]) for a in ('a', 'b')]))
        rows, samples = [], {}
        periods = [dict(month=0, phase='family', home=dict(bedrooms=3, niceness_percentile=80), funded=True)]
        funding = [dict(goal='family_grade_r1', unit='housing_outcome', overlapping_credit=True, years=[]),
                   dict(goal='travel', unit='real_usd', overlapping_credit=False,
                        years=[dict(year=2026, funded=98., planned=100.)])]
        for arm in ('a', 'b'):
            opening = dict(id=arm)
            receipt = dict(decision=dict(params={}, opening_trade=opening), compatibility=dict(worlds={}))
            samples[arm] = SimpleNamespace(receipt=receipt, seeds=[991, 992], lifespans=[1, 1], essentials=[0, 0], vectors=[[0, 0], [0, 0]])
            paths = []
            for world in (991, 992):
                o = dict(resources_usd=100, spending_pv_usd=100, estate_pv_usd=0, lifespan_months=1,
                    essential_shortfall_usd=0, goal_scores=[0, 0], goal_funded_usd=[0, 0],
                    details={k: None for k in ('goal_periods', 'essential_periods', 'spending_periods', 'tax_periods')})
                if world == 991:
                    o['housing_periods'] = deepcopy(periods)
                    o['goal_funding_by_year'] = deepcopy(funding)
                paths.append(dict(world_id=world, seed=world, observation=o))
            rows.append(dict(opening_trade=opening, goal_scorecard=[dict(id='family_grade_r1'), dict(id='travel')],
                household_resources=dict(scope=native.SCOPE, numeraire='real_usd', execution_authority=False,
                                         time_preference=0, worlds={}, paths=paths)))
        with TemporaryDirectory() as folder:
            root = Path(folder)
            (root/'score.jsonl').write_text(''.join(json.dumps(r)+'\n' for r in rows))
            for arm in ('a', 'b'):
                (root/f'scores.{arm}.csv').write_text('synthetic retained CSV; intake mocked separately\n')
            with patch.object(native, 'load_sample', side_effect=lambda p, ids: samples[p.name.split('.')[1]]):
                result = native.export(root, design, template, _check_receipt=lambda *_: None,
                                       _provenance=lambda *_: provenance)
            for arm in result['arms']:
                self.assertEqual(arm['outcomes'][0]['housing_periods'], periods)
                self.assertNotIn('housing_periods', arm['outcomes'][1])
                self.assertEqual(arm['outcomes'][0]['goal_funding_by_year'], funding)
                self.assertNotIn('goal_funding_by_year', arm['outcomes'][1])
                self.assertEqual(arm['outcomes'][0]['goal_scores'], {'family_grade_r1': 0, 'travel': 0})
