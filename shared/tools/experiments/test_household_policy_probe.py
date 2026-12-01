"""Adversarial report checks; no household files or futures are loaded."""
from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from . import household_policy_probe as probe

from .audit_household_policy_probe import audit


def fixture():
    life = dict(score=dict(attainment={'goal': 0.5}, aggregate_attainment=0.5,
                           utility=0.5**0.5), essential_failure=False,
                funding={}, observed_prefix_sha256='prefix',
                evidence=dict(goal_scores=[0.5], lifespan_months=1,
                              housing_periods=[dict(month=0)],
                              details=dict(essential_periods=[dict(month=0, shortfall_usd=0)])))
    return dict(
        admission=dict(profile=dict(goals=[dict(id='goal', weight=1)], spending=[],
                                    housing=[], rra=0.5),
                       design=dict(prefix_equity_shocks=[-0.2], suffix_equity_shocks=[-0.25]),
                       native_goal_order=['goal'], catalogue=[], incumbent_candidate_index=0),
        essential_risk_evidence=dict(status='insufficient_evidence', probability_interval=None),
        preferences_approved=False, estate_utility_weight=0, execution_authority=False,
        recommendation_eligible=False, scoring_futures_generated=0, full_life_replays=2,
        current_lives=[dict(observed_shock=-0.2, future_shock=-0.25, outcome=deepcopy(life))],
        adaptive_lives=[dict(observed_shock=-0.2, future_shock=-0.25, choice=0, outcome=deepcopy(life))],
        decision_nodes=[dict(observed_shock=-0.2, candidates=[[deepcopy(life)]], chosen=0,
                             candidate_expected_utilities=[life['score']['utility']])],
        current=dict(expected_utility=life['score']['utility'], essential_failure_scenario_fraction=0),
        adaptive=dict(expected_utility=life['score']['utility'], essential_failure_scenario_fraction=0),
        unresolved_scenario_mass=0)


class AuditTests(unittest.TestCase):
    def test_self_consistent_fixture(self):
        self.assertEqual(audit(fixture())['status'], 'passed')

    def test_tampered_evidence_and_claims_are_rejected(self):
        def change_utility(r):
            r['decision_nodes'][0]['candidates'][0][0]['score']['utility'] = 1

        def hide_essential(r):
            r['decision_nodes'][0]['candidates'][0][0]['evidence']['details']['essential_periods'][0]['shortfall_usd'] = 1

        def displayed_mean(r):
            r['decision_nodes'][0]['candidate_expected_utilities'][0] = 1

        def missing_world(r):
            r['current_lives'] = []

        def extra_world(r):
            r['adaptive_lives'].append(deepcopy(r['adaptive_lives'][0]))
            r['adaptive_lives'][-1]['future_shock'] = 0.9

        def risk_claim(r):
            r['essential_risk_evidence']['status'] = 'admissible'

        def wrong_count(r):
            r['full_life_replays'] = 1

        for mutate in (change_utility, hide_essential, displayed_mean, missing_world,
                       extra_world, risk_claim, wrong_count):
            with self.subTest(mutate=mutate.__name__):
                report = fixture()
                mutate(report)
                with self.assertRaises((ValueError, KeyError)):
                    audit(report)

    def test_unresolved_world_cannot_be_renormalized(self):
        report = fixture()
        for life in (report['current_lives'][0]['outcome'],
                     report['decision_nodes'][0]['candidates'][0][0]):
            life['essential_failure'] = True
            life['evidence']['details']['essential_periods'][0]['shortfall_usd'] = 1
        report['current']['essential_failure_scenario_fraction'] = 1
        report['decision_nodes'][0]['chosen'] = None
        report['adaptive_lives'] = []
        report['adaptive'] = dict(expected_utility=None, essential_failure_scenario_fraction=None)
        report['unresolved_scenario_mass'] = 1
        report['full_life_replays'] = 1
        self.assertEqual(audit(report)['status'], 'passed')
        report['adaptive']['expected_utility'] = 1
        with self.assertRaises(ValueError):
            audit(report)


class OrchestrationTests(unittest.TestCase):
    """Exercise completion gates with invented reports, never a native run."""

    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.binary = self.root / 'finplan'
        self.binary.write_text('stub binary')
        self.plan = self.root / 'plan.yaml'
        self.plan.write_text('synthetic plan')
        self.request = self.root / 'request.json'
        self.request.write_text(json.dumps({'lives': [{'id': 'test', 'plan': str(self.plan)}]}))
        self.design = self.root / 'design.json'
        self.design.write_text('{}')
        self.output = self.root / 'output'
        self.report = fixture()
        self.admission = {'housing_policy_probe': deepcopy(self.report['admission'])}
        self.steps = []

    def execute(self, binary, arguments, destination):
        self.steps.append((destination.name, list(map(str, arguments))))
        response = {
            'bundle.json': {},
            'export.json': {'policies': [{'params': {'gamma': 0.5}}]},
            'admission.json': self.admission,
            'report.json': self.report,
        }[destination.name]
        probe.write(destination, response)
        return response

    def run_probe(self, **kwargs):
        return probe.run(self.binary, self.request, self.design, self.output, relative_risk_aversion=0.5, **kwargs)

    def test_validate_only_stops_before_execution_and_receipt(self):
        with patch.object(probe, 'execute', side_effect=self.execute):
            self.assertEqual(self.run_probe(validate_only=True), self.admission)
        self.assertEqual([name for name, _ in self.steps],
                         ['bundle.json', 'export.json', 'admission.json'])
        self.assertIn('--validate_only', self.steps[-1][1])
        self.assertFalse((self.output / 'report.json').exists())
        self.assertFalse((self.output / 'receipt.json').exists())

    def test_completion_retains_inputs_and_uses_identical_score_arguments(self):
        with patch.object(probe, 'execute', side_effect=self.execute):
            result = self.run_probe()
        self.assertEqual(result['current'], self.report['current'])
        self.assertEqual(self.steps[-2][1], self.steps[-1][1] + ['--validate_only'])
        self.assertEqual(json.loads((self.output / 'design.json').read_text()), {})
        self.assertEqual(json.loads((self.output / 'trial.json').read_text())['seeds'], [0])
        receipt = json.loads((self.output / 'receipt.json').read_text())
        self.assertEqual(receipt['report_sha256'], probe.digest(self.output / 'report.json'))
        self.assertFalse(receipt['execution_authority'])
        self.assertEqual(json.loads((self.output / 'audit.json').read_text())['status'], 'passed')

    def test_failure_never_leaves_a_completion_receipt(self):
        for failure in ('native', 'admission', 'audit', 'inputs'):
            with self.subTest(failure=failure):
                self.output = self.root / failure
                self.report = fixture()

                def execute(binary, arguments, destination):
                    if destination.name == 'report.json':
                        if failure == 'native':
                            raise RuntimeError('synthetic engine failure')
                        if failure == 'admission':
                            self.report['admission']['design']['max_replays'] = 999
                        if failure == 'audit':
                            self.report['current']['expected_utility'] = 99
                        if failure == 'inputs':
                            self.design.write_text('{"changed": true}')
                    return self.execute(binary, arguments, destination)

                with patch.object(probe, 'execute', side_effect=execute):
                    with self.assertRaises((RuntimeError, ValueError)):
                        self.run_probe()
                self.assertFalse((self.output / 'receipt.json').exists())


if __name__ == '__main__':
    unittest.main()


def test_probe_requires_a_valid_explicit_preference(tmp_path):
    import pytest
    for invalid in (0, -1, float('nan'), float('inf')):
        with pytest.raises(ValueError, match='explicit input'):
            probe.run(tmp_path/'binary', tmp_path/'request', tmp_path/'design',
                      tmp_path/'output', relative_risk_aversion=invalid)
    assert not (tmp_path/'output').exists()
