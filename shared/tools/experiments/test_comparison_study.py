"""Synthetic lifecycle checks; none of these fixtures is a native model run."""
from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest

from tools.comparison.contract import digest, seal
from tools.comparison.fixtures import examples
from tools.comparison.study import bind, evaluate, freeze, headers, read_sealed


class ComparisonStudy(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.study = Path(self.tmp.name) / 'study'
        self.old, family = examples()['stable_gain']
        self.packet = deepcopy(self.old)
        self.packet['sample_status'] = 'fresh_fixed_design'
        for arm, name in zip(self.packet['arms'], ('baseline', 'lot_initial_1_us_basis')):
            arm['id'] = name
            for row in arm['outcomes']:
                row['world_id'] += 1000
        self.packet = seal(self.packet)
        self.template = deepcopy(self.packet)
        for arm in self.template['arms']:
            arm['outcomes'] = []
        self.template = seal(self.template)
        self.request = dict(account='synthetic', as_of='2026-10-01',
                            lots=[dict(symbol='TEST', value_usd=100), dict(symbol='TEST', value_usd=100)],
                            candidates=[dict(id=name, sales=[dict(lot=i, fraction=1)],
                                             buys=[dict(symbol='BUY', value_usd=100)], fees_usd=1)
                                        for i, name in enumerate(('baseline', 'lot_initial_1_us_basis'))])
        self.families = {'resources': family}
        self.worlds = [r['world_id'] for r in self.packet['arms'][0]['outcomes']]
        self.inputs = {'synthetic-household': digest('synthetic-household')}

    def freeze(self):
        return freeze(self.study, self.request, self.families, [self.old], self.worlds,
                      self.packet['goals'], self.inputs)

    def producer(self, design):
        return dict(strategy='conditional-plan', request_sha256=digest(design['request']),
                    world_ids_sha256=digest(design['world_ids']),
                    scenario_inputs_sha256=digest(design['scenario_inputs']),
                    opening_trade_comparison_supported=True,
                    validation_evidence={'SYNTHETIC_TEST_ONLY': digest('not a native run')},
                    accounting_scope=self.template['accounting']['scope'],
                    engine_sha256=self.template['arms'][0]['provenance']['engine'])

    def test_complete_lifecycle_and_no_overwrite(self):
        design = self.freeze()
        bind(self.study, self.template, self.producer(design))
        result = evaluate(self.study, self.packet)
        self.assertEqual(result['results']['resources']['status'], 'stable_preference')
        self.assertFalse(result['execution_authority'])
        self.assertTrue((self.study / 'analysis/manifest.json').is_file())
        with self.assertRaises(FileExistsError):
            evaluate(self.study, self.packet)
        with self.assertRaises(ValueError):
            bind(self.study, self.template, self.producer(design))
        with self.assertRaises(FileExistsError):
            self.freeze()

    def test_old_worlds_and_unallocated_multiple_comparisons_rejected(self):
        self.worlds[0] = 0
        with self.assertRaisesRegex(ValueError, 'reuses'):
            self.freeze()
        self.worlds[0] = 1000
        self.families['second'] = deepcopy(self.families['resources'])
        with self.assertRaisesRegex(ValueError, 'allocate'):
            self.freeze()

    def test_no_binding_means_no_analysis(self):
        self.freeze()
        with self.assertRaises(FileNotFoundError):
            evaluate(self.study, self.packet)
        self.assertFalse((self.study / 'analysis').exists())

    def test_native_blocker_and_older_continuation_fail_closed(self):
        design = self.freeze()
        producer = self.producer(design)
        producer['opening_trade_comparison_supported'] = False
        with self.assertRaisesRegex(ValueError, 'unavailable'):
            bind(self.study, self.template, producer)
        producer = self.producer(design)
        producer['strategy'] = 'tpawg-with-housing'
        with self.assertRaisesRegex(ValueError, 'conditional-plan'):
            bind(self.study, self.template, producer)
        self.assertFalse((self.study / 'binding.json').exists())

    def test_model_basket_world_and_input_binding(self):
        design = self.freeze()
        for key in ('engine_sha256', 'request_sha256', 'world_ids_sha256', 'scenario_inputs_sha256'):
            with self.subTest(key=key):
                producer = self.producer(design)
                producer[key] = 'f' * 64
                with self.assertRaises(ValueError):
                    bind(self.study, self.template, producer)

    def test_outcomes_cannot_be_used_to_create_binding(self):
        design = self.freeze()
        with self.assertRaisesRegex(ValueError, 'before generating'):
            bind(self.study, self.packet, self.producer(design))

    def test_incomplete_and_substituted_samples_not_analyzed(self):
        design = self.freeze()
        bind(self.study, self.template, self.producer(design))
        for mutation in ('remove', 'substitute', 'extra'):
            packet = deepcopy(self.packet)
            for arm in packet['arms']:
                if mutation == 'remove':
                    arm['outcomes'].pop()
                elif mutation == 'substitute':
                    arm['outcomes'][0]['world_id'] = 999999
                else:
                    arm['outcomes'].append(dict(arm['outcomes'][0], world_id=999999))
            with self.assertRaisesRegex(ValueError, 'study worlds'):
                evaluate(self.study, seal(packet))
        self.assertFalse((self.study / 'analysis').exists())

    def test_drift_cannot_be_relabeled_as_fresh(self):
        design = self.freeze()
        bind(self.study, self.template, self.producer(design))
        mutations = [lambda p: p.update(sample_status='previously_examined'),
                     lambda p: p['accounting'].update(discount_rate=.02),
                     lambda p: p['arms'][0]['provenance'].update(engine='f' * 64),
                     lambda p: p['arms'][0]['provenance'].update(decision='f' * 64)]
        for mutate in mutations:
            packet = deepcopy(self.packet)
            mutate(packet)
            with self.assertRaisesRegex(ValueError, 'prebound'):
                evaluate(self.study, seal(packet))

    def test_export_identity_may_change_but_pairing_still_checked(self):
        design = self.freeze()
        bind(self.study, self.template, self.producer(design))
        packet = deepcopy(self.packet)
        for arm in packet['arms']:
            arm['outcomes'].reverse()
            arm['provenance']['source'] = digest(arm['outcomes'])
        packet['arms'].reverse()
        self.assertEqual(headers(packet), headers(self.template))
        result = evaluate(self.study, seal(packet))
        self.assertEqual(result['results']['resources']['status'], 'stable_preference')

    def test_changed_design_and_goal_meaning_are_rejected(self):
        design = self.freeze()
        template = deepcopy(self.template)
        template['goals'][0]['score_definition'] = 'different meaning'
        with self.assertRaisesRegex(ValueError, 'goal semantics'):
            bind(self.study, seal(template), self.producer(design))
        bind(self.study, self.template, self.producer(design))
        design['families']['resources']['gamma'] = 2
        (self.study / 'design.json').write_text(json.dumps(design))
        with self.assertRaisesRegex(ValueError, 'changed sealed'):
            read_sealed(self.study / 'design.json')
        (self.study / 'design.json').write_text(json.dumps(seal(design)))
        with self.assertRaisesRegex(ValueError, 'after binding'):
            evaluate(self.study, self.packet)


if __name__ == '__main__':
    unittest.main()
