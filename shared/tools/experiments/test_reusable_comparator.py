from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from tools.comparison import compare
from tools.comparison.contract import seal,validate
from tools.comparison.fixtures import examples,family,packet


class ReusableComparator(unittest.TestCase):
    def test_all_three_states_with_supported_preference_witnesses(self):
        expected=dict(stable_gain='stable_preference',spending_estate_tradeoff='preference_dependent_tradeoff',
                      goal_resource_tradeoff='preference_dependent_tradeoff',joint_goal_tradeoff='preference_dependent_tradeoff',
                      noisy_gain='insufficient_evidence',identical_sample='insufficient_evidence',missing_timing='insufficient_evidence')
        for key,(p,f) in examples().items():
            with self.subTest(key=key):
                r=compare(p,'a','b',f)
                self.assertEqual(r['status'],expected[key],r)
                self.assertFalse(r['execution_authority'])
                if 'witnesses' in r:
                    self.assertLess(r['witnesses']['reference']['interval'][1],0)
                    self.assertGreater(r['witnesses']['candidate']['interval'][0],0)

    def test_reversal_and_order_invariance(self):
        p,f=examples()['stable_gain']
        r=compare(p,'a','b',f)
        reverse=compare(p,'b','a',f)
        self.assertEqual(r['preferred'],reverse['preferred'])
        for arm in p['arms']:arm['outcomes'].reverse()
        changed=compare(seal(p),'a','b',f)
        self.assertEqual(changed['sampling'],r['sampling'])

    def test_noise_is_not_preference_conflict(self):
        p,f=examples()['noisy_gain']
        r=compare(p,'a','b',f)
        self.assertNotIn('witnesses',r)
        self.assertIn('sampling_or_numerical_uncertainty_at_fixed_probes',r['reasons'])

    def test_joint_feature_exposes_omitted_preference(self):
        p,f=examples()['joint_goal_tradeoff']
        full=compare(p,'a','b',f)
        f['goal_bonus_budget']=0;f['features']=[]
        narrow=compare(p,'a','b',f)
        self.assertEqual(narrow['status'],'stable_preference')
        self.assertEqual(narrow['preferred'],'a')
        self.assertEqual(full['witnesses']['candidate']['bonus_goals'],['g0','g1'])

    def test_contract_rejects_mixed_worlds_identity_drift_and_tampering(self):
        p,f=examples()['stable_gain']
        mutations=[lambda q:q['arms'][0]['provenance'].update(engine='f'*64),
                   lambda q:q['arms'][0]['outcomes'][0].update(world_id=999),
                   lambda q:q['arms'][0]['outcomes'][0].update(lifespan_months=99),
                   lambda q:q['arms'][0]['outcomes'].append(q['arms'][0]['outcomes'][0]),
                   lambda q:q['accounting'].update(numeraire='nominal_cad'),
                   lambda q:q['arms'][0]['outcomes'][0]['goal_scores'].pop('g1'),
                   lambda q:q['arms'][0]['outcomes'][0]['details'].pop('goal_periods')]
        for mutate in mutations:
            q=deepcopy(p);mutate(q)
            r=compare(seal(q),'a','b',f)
            self.assertEqual(r['status'],'insufficient_evidence')
            self.assertEqual(r['reasons'],['invalid_or_incompatible_input'])
        p['arms'][0]['label']='modified'
        self.assertEqual(compare(p,'a','b',f)['reasons'],['invalid_or_incompatible_input'])

    def test_missing_is_not_zero_and_required_timing_fails_closed(self):
        p,f=examples()['stable_gain']
        p['arms'][0]['outcomes'][0]['spending_pv_usd']=None
        r=compare(seal(p),'a','b',f)
        self.assertEqual(r['missing_capabilities'],['spending_pv_usd'])
        p,f=examples()['missing_timing']
        self.assertEqual(compare(p,'a','b',f)['missing_capabilities'],['goal_periods'])

    def test_detailed_outcomes_are_retained_and_shape_checked(self):
        p,f=examples()['stable_gain']
        details=p['arms'][0]['outcomes'][0]['details']
        details['goal_periods']=[dict(goal=g,month=1,planned_usd=100,funded_usd=50,late_funded_usd=0) for g in ('g0','g1')]
        validate(seal(p))
        details['goal_periods'][0]['late_funded_usd']=51
        with self.assertRaises(ValueError):validate(seal(p))

    def test_empty_details_cannot_masquerade_as_complete_funding(self):
        p,f=examples()['stable_gain']
        p['arms'][0]['outcomes'][0]['details']['goal_periods']=[]
        self.assertEqual(compare(seal(p),'a','b',f)['reasons'],['invalid_or_incompatible_input'])

    def test_monthly_accounting_reconciliation_and_tax_refunds(self):
        p,_=examples()['stable_gain']
        row=p['arms'][0]['outcomes'][0]
        row['details']['spending_periods']=[dict(month=0,realized_usd=row['spending_pv_usd'])]
        row['details']['essential_periods']=[dict(month=0,need_usd=100,shortfall_usd=0)]
        row['details']['tax_periods']=[dict(month=0,assessed_usd=-10,paid_usd=0,refunded_usd=10,unpaid_balance_usd=0)]
        validate(seal(p))
        row['details']['spending_periods'][0]['realized_usd']+=10
        with self.assertRaises(ValueError):validate(seal(p))

    def test_malformed_json_values_return_a_structured_gap(self):
        p,f=examples()['stable_gain']
        for bad in (None,[],42,'not a packet'):
            self.assertEqual(compare(bad,'a','b',f)['status'],'insufficient_evidence')
            self.assertEqual(compare(p,'a','b',bad)['status'],'insufficient_evidence')

    def test_essential_constraint_is_explicit_not_inferred(self):
        p,f=examples()['stable_gain']
        p['arms'][1]['outcomes'][0]['essential_shortfall_usd']=100;p=seal(p)
        self.assertEqual(compare(p,'a','b',f)['status'],'stable_preference')
        f['essential_rule']='sampled_no_worsening'
        self.assertEqual(compare(p,'a','b',f)['reasons'],['declared_essential_constraint_failed'])

    def test_family_settings_are_validated_and_cell_budget_honored(self):
        p,f=examples()['spending_estate_tradeoff']
        f['sampling_probes']=[1]
        self.assertEqual(compare(p,'a','b',f)['reasons'],['invalid_or_incompatible_input'])
        f=family();f['max_cells']=1
        r=compare(p,'a','b',f)
        self.assertEqual(len(r['empirical_preference']['cells']),1)
        self.assertEqual(r['status'],'preference_dependent_tradeoff')

    def test_finite_probe_adjustment_includes_every_bonus_vertex(self):
        p,f=examples()['joint_goal_tradeoff']
        r=compare(p,'a','b',f)
        self.assertEqual(len(r['sampling']['probes']),4)
        self.assertEqual(r['sampling']['alpha_per_probe'],.05/4)

    def test_cli_is_reusable_and_refuses_overwrite(self):
        p,f=examples()['stable_gain']
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);(root/'packet.json').write_text(json.dumps(p));(root/'family.json').write_text(json.dumps(f))
            cmd=[sys.executable,'-m','tools.comparison.cli','--outcomes',str(root/'packet.json'),'--family',str(root/'family.json'),
                 '--reference','a','--candidate','b','--output',str(root/'result.json')]
            self.assertEqual(subprocess.run(cmd,capture_output=True,text=True).returncode,0)
            self.assertEqual(json.loads((root/'result.json').read_text())['status'],'stable_preference')
            self.assertNotEqual(subprocess.run(cmd,capture_output=True,text=True).returncode,0)


if __name__=='__main__':unittest.main()
