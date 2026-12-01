"""Invented export fixtures only; never generates or reads reserved futures."""
from copy import deepcopy
import json
import math
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from tools.comparison.native_audit import audit, audit_policy, audit_goal_years, main, sha
from tools.comparison.native import SCOPE, check_resource_accounting, seed_digest


class NativeIntakeAudit(unittest.TestCase):
    def test_annual_goal_evidence_preserves_units_calendar_and_totals(self):
        observation = dict(lifespan_months=6, goal_funded_usd=[100, 1.5],
            goal_funding_by_year=[
                dict(goal='travel', unit='real_usd', overlapping_credit=False,
                     years=[dict(year=2026,funded=50,planned=75),dict(year=2027,funded=50,planned=75)]),
                dict(goal='home', unit='housing_outcome', overlapping_credit=True,
                     years=[dict(year=2026,funded=1,planned=1),dict(year=2027,funded=.5,planned=1)])])
        audit_goal_years(observation, ['travel','home'], '2026-10-05')
        for change in ('total','year','unit','order'):
            invalid = deepcopy(observation)
            rows = invalid['goal_funding_by_year']
            if change == 'total': rows[0]['years'][0]['funded'] += 1
            if change == 'year': rows[0]['years'][0]['year'] = 2025
            if change == 'unit': rows[1]['unit'] = 'USD'
            if change == 'order': rows.reverse()
            with self.subTest(change=change), self.assertRaises(ValueError):
                audit_goal_years(invalid, ['travel','home'], '2026-10-05')

    def test_standalone_cli_audits_the_declared_roster_without_a_fake_comparison(self):
        validation, _ = self.policy_fixture()
        receipt = self.root/'policy-validation.jsonl'
        receipt.write_text(json.dumps(validation)+'\n')
        worlds = self.root/'worlds.json'
        worlds.write_text('[991,992]')
        output = self.root/'audit.json'
        args = ['native_audit', '--directory', str(self.root), '--validation', str(receipt),
                '--policy-worlds', str(worlds), '--output', str(output)]
        with patch('sys.argv', args), patch('builtins.print'):
            main()
        checked = json.loads(output.read_text())
        self.assertEqual(checked['kind'], 'native_policy_export_audit')
        self.assertEqual(checked['world_ids'], [991,992])
        self.assertFalse(checked['recommendation_eligible'])
        self.assertFalse(checked['execution_authority'])
        output.unlink()
        worlds.write_text('[991,993]')
        with patch('sys.argv', args), self.assertRaisesRegex(ValueError, 'requested worlds'):
            main()
        self.assertFalse(output.exists())
        worlds.write_text('[991,992]')
        receipt.write_text((json.dumps(validation)+'\n')*2)
        with patch('sys.argv', args), self.assertRaisesRegex(ValueError, 'exactly one'):
            main()
        self.assertFalse(output.exists())

    def policy_fixture(self):
        validation = deepcopy(self.validations[0])
        validation.update(kind='conditional_policy_validation', opening_trade=None,
                          accounting_scope=SCOPE, relative_risk_aversion=.79)
        receipt = json.loads((self.root/'scores.a.csv.provenance.json').read_text())
        receipt['decision'].pop('opening_trade')
        policy = dict(schema_version=2, accounting=dict(schema_version=1),
                      own_source=dict(fingerprint='3'*64), assumptions=dict(gamma=.79))
        receipt['decision']['params'] = policy
        model = dict(annual_tax_aggregation='source_date_nominal', tax_reference_validated=False)
        receipt['binding'].update(household_accounting=policy['accounting'], investment_accounting=model)
        receipt['futures']['seed_digest'] = seed_digest([991, 992])
        validation['provenance'] = {k:deepcopy(v) for k,v in receipt.items() if k != 'retained_scores'}
        (self.root/'scores.csv').write_bytes((self.root/'scores.a.csv').read_bytes())
        (self.root/'scores.csv.provenance.json').write_text(json.dumps(receipt))
        row = deepcopy(self.rows[0]); row.pop('opening_trade')
        row['household_accounting'] = policy['accounting']
        row['execution_tax_status'] = [dict(seed=w, unresolved_inherited_losses=[],
            canadian_finalization=dict(mode='window_evidence_only', open_sale_windows=0,
                closed_unresolved_sales=0, unbound_opening_sales=0)) for w in [991,992]]
        row['household_resources'].update(investment_accounting=model,
            worlds=receipt['compatibility']['worlds'], scope=SCOPE, gamma=.79,
            numeraire='real_usd', execution_authority=False)
        for path in row['household_resources']['paths']:
            path['observation'].update(goal_funded_usd=[1500], details=dict(
                goal_periods=None, essential_periods=None, tax_periods=None,
                spending_periods=[dict(month=m, realized_usd=250) for m in range(12)]))
        (self.root/'score.jsonl').write_text(json.dumps(row)+'\n')
        return validation, row

    def test_policy_export_requires_complete_tax_status(self):
        validation, row = self.policy_fixture()
        for status in (None, [], [row['execution_tax_status'][0]]*2):
            (self.root/'score.jsonl').write_text(json.dumps(dict(row, execution_tax_status=status)))
            with self.subTest(status=status), self.assertRaisesRegex(ValueError, 'tax status'):
                audit_policy(self.root, validation, [991,992])

    def test_accounted_reference_completion_is_checked_against_admitted_inputs(self):
        validation, row = self.policy_fixture()
        path = self.root/'scores.csv.provenance.json'
        receipt = json.loads(path.read_text())
        receipt['decision']['params'].update(accounted_reference=True,
            own=dict(income=[0]*12, essential=[100]*12, flexible=[50]*12))
        declaration = dict(input_sha256='a'*64, reference_worlds_generated=0,
            scoring_futures_used=False, inputs=dict(engine=deepcopy(receipt['engine']),
                adopted_household=deepcopy(receipt['household']),
                accounting_and_execution=deepcopy(receipt['binding']),
                tax_mode=receipt['scoring'].get('tax_mode'),
                policy=deepcopy(receipt['decision']['params']),
                reference_scope='adopted_opening_before_proposed_trades',
                control_world=dict(kind='native_accounted_deterministic_control_v1')))
        receipt['decision']['accounted_reference'] = declaration
        validation['provenance'] = deepcopy(receipt)
        validation['accounted_reference'] = deepcopy(declaration)
        completed = dict(declaration, reference_worlds_generated=1,
                         observation_sha256='b'*64, months=12)
        receipt['accounted_reference'] = completed
        row['accounted_reference'] = completed
        path.write_text(json.dumps(receipt))
        (self.root/'score.jsonl').write_text(json.dumps(row)+'\n')
        self.assertEqual(audit_policy(self.root, validation, [991,992])['status'], 'pass')
        from tools.comparison.batches import compatible_receipt
        compatible_receipt(receipt, validation['provenance'])
        for key, value in [('input_sha256','c'*64), ('months',11),
                           ('scoring_futures_used',True), ('observation_sha256',None),
                           ('reference_worlds_generated',0)]:
            altered = deepcopy(receipt)
            altered['accounted_reference'][key] = value
            path.write_text(json.dumps(altered))
            output = dict(row, accounted_reference=altered['accounted_reference'])
            (self.root/'score.jsonl').write_text(json.dumps(output)+'\n')
            with self.subTest(key=key), self.assertRaises(ValueError):
                audit_policy(self.root, validation, [991,992])
        # A receipt cannot erase the capability and quietly fall back to the
        # old audit contract when its native policy explicitly requires it.
        erased = deepcopy(receipt)
        erased.pop('accounted_reference')
        erased['decision'].pop('accounted_reference')
        path.write_text(json.dumps(erased))
        with self.assertRaises(ValueError):
            audit_policy(self.root, validation, [991,992])

    def test_native_policy_reuses_outcome_audit_without_inventing_trades(self):
        validation, _ = self.policy_fixture()
        result = audit_policy(self.root, validation, [991, 992])
        self.assertEqual(result['status'], 'pass')
        self.assertEqual(result['world_ids'], [991, 992])
        self.assertFalse(result['recommendation_eligible'])
        self.assertFalse(result['execution_authority'])

    def test_policy_retains_the_shared_monthly_detail_and_funded_goal_contract(self):
        validation, row = self.policy_fixture()
        changes = [lambda o: o.update(goal_funded_usd=[-1]),
                   lambda o: o['details'].pop('tax_periods'),
                   lambda o: o['details']['spending_periods'][0].update(realized_usd=251)]
        for change in changes:
            changed = deepcopy(row)
            change(changed['household_resources']['paths'][0]['observation'])
            (self.root/'score.jsonl').write_text(json.dumps(changed)+'\n')
            with self.subTest(change=change), self.assertRaises(ValueError):
                audit_policy(self.root, validation, [991, 992])

    def test_native_policy_requires_matching_zero_world_preflight(self):
        validation, _ = self.policy_fixture()
        for key, value in [('kind', 'conditional_comparison_validation'), ('worlds_generated', 1),
                           ('opening_trade', {'id':'fake'}), ('execution_authority', True)]:
            changed = deepcopy(validation); changed[key] = value
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, 'zero-world'):
                audit_policy(self.root, changed, [991, 992])
        with self.assertRaisesRegex(ValueError, 'requested worlds'):
            audit_policy(self.root, validation, [991, 993])

    def test_policy_path_goal_and_accounting_changes_fail_shared_reconciliation(self):
        validation, row = self.policy_fixture()
        row['household_resources']['paths'][0]['observation']['goal_scores'][0] -= 5e-9
        (self.root/'score.jsonl').write_text(json.dumps(row)+'\n')
        with self.assertRaisesRegex(ValueError, 'goal score differs'):
            audit_policy(self.root, validation, [991, 992])
        validation, row = self.policy_fixture()
        row['household_resources']['investment_accounting']['tax_reference_validated'] = True
        (self.root/'score.jsonl').write_text(json.dumps(row)+'\n')
        with self.assertRaisesRegex(ValueError, 'accounting differs'):
            audit_policy(self.root, validation, [991, 992])

    def test_policy_resource_units_and_world_identity_cannot_change(self):
        validation, row = self.policy_fixture()
        for key, value in [('numeraire','nominal_usd'), ('worlds',{}), ('scope','fixed-rent'),
                           ('gamma', .8), ('execution_authority', True)]:
            changed = deepcopy(row); changed['household_resources'][key] = value
            (self.root/'score.jsonl').write_text(json.dumps(changed)+'\n')
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, 'resource contract differs'):
                audit_policy(self.root, validation, [991, 992])

    def test_nominal_resources_retain_the_bound_accounting_capability(self):
        model = dict(annual_tax_aggregation='source_date_nominal', tax_reference_validated=False)
        receipt = dict(binding=dict(investment_accounting=model),
                       decision=dict(params=dict(accounting={'schema_version': 1})))
        resource = dict(investment_accounting=deepcopy(model))
        check_resource_accounting(resource, receipt)
        for changed in ({}, dict(investment_accounting=dict(model, tax_reference_validated=True)),
                        dict(investment_accounting=dict(model, annual_tax_aggregation='real'))):
            with self.subTest(changed=changed), self.assertRaisesRegex(ValueError, 'accounting differs'):
                check_resource_accounting(changed, receipt)
        receipt['binding'] = {}
        with self.assertRaisesRegex(ValueError, 'accounting is missing'):
            check_resource_accounting({}, receipt)

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.design = dict(reference='a', candidate='b', world_ids=[991, 992],
                           goals=[dict(id='g', score_definition='fraction', label='Synthetic')])
        self.rows, self.validations = [], []
        for arm in ('a', 'b'):
            opening = dict(id=arm, candidate=dict(id=arm))
            receipt = dict(schema_version=1, binding={'fixed': True},
                           compatibility=dict(worlds={'deck': 'synthetic'}, scoring={'v': 1}, goals={'g': 'fraction'}),
                           decision=dict(strategy='conditional-plan', params={}, opening_trade=opening),
                           engine={'executable_sha256': '1' * 64}, household={'inputs_sha256': '2' * 64},
                           futures={'seed_count': 2}, scoring={'v': 1})
            self.validations.append(dict(kind='conditional_comparison_validation', worlds_generated=0,
                                         execution_authority=False, discount_rate=0,
                                         opening_trade=opening, provenance=deepcopy(receipt)))
            path = self.root / f'scores.{arm}.csv'
            path.write_text('seed,g,essential_shortfall,lifespan_months,terminal_wealth\n991,0.5,0,12,1000\n992,1,0,12,2000\n')
            receipt['retained_scores'] = {'sha256': sha(path)}
            Path(str(path) + '.provenance.json').write_text(json.dumps(receipt))
            self.rows.append(dict(opening_trade=opening, goal_scorecard=[{'id': 'g'}],
                                  per_path=[dict(seed=seed, terminal_wealth=wealth, lifespan_months=12, essential_shortfall=0)
                                            for seed, wealth in ((991, 1000), (992, 2000))],
                                  household_resources=dict(time_preference=0, paths=[
                                      dict(seed=seed, world_id=seed, observation=dict(lifespan_months=12,
                                           spending_pv_usd=3000, estate_pv_usd=wealth, resources_usd=3000+wealth,
                                           essential_shortfall_usd=0, goal_scores=[score]))
                                      for seed, wealth, score in ((991, 1000, .5), (992, 2000, 1))])))

    def run_audit(self):
        (self.root / 'score.jsonl').write_text(''.join(json.dumps(r) + '\n' for r in self.rows))
        return audit(self.root, self.design, self.validations)

    def test_valid_export_has_no_ranking_or_execution_authority(self):
        result = self.run_audit()
        self.assertEqual(result['status'], 'pass')
        self.assertEqual(result['arms'], {'a': 2, 'b': 2})
        self.assertFalse(result['ranking_performed'])
        self.assertFalse(result['execution_authority'])

    def test_estate_plus_resource_drift_no_longer_passes(self):
        o = self.rows[1]['household_resources']['paths'][0]['observation']
        o['estate_pv_usd'] += 1000
        o['resources_usd'] += 1000
        with self.assertRaisesRegex(ValueError, 'discounted estate'):
            self.run_audit()

    def test_score_drift_smaller_than_old_tolerance_is_rejected(self):
        self.rows[1]['household_resources']['paths'][0]['observation']['goal_scores'][0] -= 5e-9
        with self.assertRaisesRegex(ValueError, 'goal score differs'):
            self.run_audit()

    def test_duplicate_validation_and_disagreeing_opening_rejected(self):
        original = deepcopy(self.validations)
        self.validations.append(deepcopy(self.validations[0]))
        with self.assertRaisesRegex(ValueError, 'duplicate selected validation'):
            self.run_audit()
        self.validations = original
        self.validations[0]['opening_trade'] = dict(id='a', candidate={'id': 'wrong'})
        with self.assertRaisesRegex(ValueError, 'opening differs'):
            self.run_audit()

    def test_per_path_world_and_lifetime_mismatches_rejected(self):
        original = deepcopy(self.rows)
        self.rows[0]['per_path'].append(deepcopy(self.rows[0]['per_path'][0]))
        with self.assertRaisesRegex(ValueError, 'duplicate native world'):
            self.run_audit()
        self.rows = deepcopy(original)
        self.rows[0]['per_path'].pop()
        with self.assertRaisesRegex(ValueError, 'world roster'):
            self.run_audit()
        self.rows = original
        self.rows[0]['per_path'][0]['lifespan_months'] += 1
        with self.assertRaisesRegex(ValueError, 'lifetimes differ'):
            self.run_audit()

    def test_terminal_wealth_csv_and_essential_receipts_reconciled(self):
        original = deepcopy(self.rows)
        self.rows[0]['per_path'][0]['terminal_wealth'] += 1
        with self.assertRaisesRegex(ValueError, 'terminal wealth'):
            self.run_audit()
        self.rows = original
        self.rows[0]['per_path'][0]['essential_shortfall'] += 1
        with self.assertRaisesRegex(ValueError, 'essential shortfall'):
            self.run_audit()

    def test_discount_and_order_are_applied_consistently(self):
        for row, validation in zip(self.rows, self.validations):
            row['household_resources']['time_preference'] = .03
            validation['discount_rate'] = .03
            for path in row['household_resources']['paths']:
                o = path['observation']
                o['estate_pv_usd'] *= math.exp(-.03)
                o['resources_usd'] = o['spending_pv_usd'] + o['estate_pv_usd']
            row['per_path'].reverse()
            row['household_resources']['paths'].reverse()
        self.assertEqual(self.run_audit()['status'], 'pass')

    def test_changed_completed_producer_identity_rejected(self):
        path = self.root / 'scores.a.csv.provenance.json'
        receipt = json.loads(path.read_text())
        receipt['engine']['executable_sha256'] = 'f' * 64
        path.write_text(json.dumps(receipt))
        with self.assertRaisesRegex(ValueError, 'differs from validation: engine'):
            self.run_audit()

    def test_changed_csv_rejected(self):
        path = self.root / 'scores.a.csv'
        path.write_text(path.read_text().replace('1000', '1001'))
        with self.assertRaisesRegex(ValueError, 'CSV does not match'):
            self.run_audit()


if __name__ == '__main__':
    unittest.main()
