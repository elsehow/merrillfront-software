"""Housing trace survives the actual paired export; synthetic observations only."""
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from tools.comparison import native
from tools.comparison.contract import OUTCOMES, seal


class HousingQualityExport(unittest.TestCase):
    def test_native_export_preserves_housing_trace_and_legacy_absence(self):
        provenance = {k: 'a'*64 for k in ('engine', 'household', 'worlds', 'scoring', 'accounting', 'decision', 'source')}
        design = dict(reference='a', candidate='b', world_ids=[991, 992])
        template = seal(dict(schema_version=2, kind='paired_plan_outcomes', sample_status='synthetic',
            accounting=dict(numeraire='real_usd', scope=native.SCOPE, outcomes=OUTCOMES),
            arms=[dict(id=a, label=a, provenance=provenance, outcomes=[]) for a in ('a', 'b')]))
        rows, samples = [], {}
        periods = [dict(month=0, phase='family', home=dict(bedrooms=3, niceness_percentile=80), funded=True)]
        for arm in ('a', 'b'):
            opening = dict(id=arm)
            receipt = dict(decision=dict(params={}, opening_trade=opening), compatibility=dict(worlds={}))
            samples[arm] = SimpleNamespace(receipt=receipt, seeds=[991, 992], lifespans=[1, 1], essentials=[0, 0],
                                           terminal_wealth=[0, 0], flexible_planned=[100, 100], flexible_paid=[98, 98])
            paths = []
            for world in (991, 992):
                o = dict(lifespan_months=1, essential_shortfall_usd=0, terminal_wealth_usd=0,
                    flexible_planned_usd=100, flexible_paid_usd=98,
                    details={k: None for k in ('essential_periods', 'tax_periods')})
                if world == 991:
                    o['housing_periods'] = deepcopy(periods)
                paths.append(dict(world_id=world, seed=world, observation=o))
            rows.append(dict(opening_trade=opening,
                path_outcomes=dict(scope=native.SCOPE, outcomes=OUTCOMES, numeraire='real_usd',
                                   execution_authority=False, worlds={}, paths=paths)))
        with TemporaryDirectory() as folder:
            root = Path(folder)
            (root/'score.jsonl').write_text(''.join(json.dumps(r)+'\n' for r in rows))
            for arm in ('a', 'b'):
                (root/f'scores.{arm}.csv').write_text('synthetic retained CSV; intake mocked separately\n')
            with patch.object(native, 'load_sample', side_effect=lambda p: samples[p.name.split('.')[1]]):
                result = native.export(root, design, template, _check_receipt=lambda *_: None,
                                       _provenance=lambda *_: provenance)
            for arm in result['arms']:
                self.assertEqual(arm['outcomes'][0]['housing_periods'], periods)
                self.assertNotIn('housing_periods', arm['outcomes'][1])
                self.assertEqual(arm['outcomes'][0]['flexible_paid_usd'], 98)
