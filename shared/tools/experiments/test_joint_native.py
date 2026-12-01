"""Synthetic receipt boundaries; no household inputs or sampled outcomes."""
from copy import deepcopy
import unittest

from tools.comparison import joint_native, native
from tools.comparison.contract import digest, pair


class JointNative(unittest.TestCase):
    def setUp(self):
        request = dict(candidates=[dict(id=name, sales=[], buys=[], fees_usd=0)
                                   for name in ('baseline', 'alternative')])
        self.design = dict(reference='baseline', candidate='alternative', request=request,
            world_ids=[991, 992], goals=[dict(id='g', label='Goal', score_definition='fraction')],
            scenario_inputs=dict(conditional_policy_set_sha256='1'*64))
        self.rows = []
        for i, candidate in enumerate(request['candidates']):
            receipt = dict(engine=dict(executable_sha256='2'*64), household=dict(inputs_sha256='3'*64),
                futures=dict(seed_count=2, seed_digest=native.seed_digest([991, 992])),
                scoring=dict(tax_mode='native'), binding=dict(account_continuation=[dict(owner='alice', access=None)]),
                compatibility=dict(worlds=dict(deck='synthetic'), goals=dict(g='fraction')),
                decision=dict(strategy='conditional-plan', retirement_continuation={},
                    params=dict(schema_version=1, expected_wealth_usd=1000,
                        assumptions=dict(gamma=.79), own_source=dict(fingerprint='4'*64),
                        own=dict(income=[1, 2]), shared=[dict(until_month=12, held_stock=.6 if i == 0 else .2,
                            source=dict(fingerprint='5'*64), forecast=dict(income=[1, 2]))]),
                    opening_trade=dict(id=candidate['id'], request_sha256=digest(request),
                        candidate=dict(candidate, cash_topup_usd=0), intervention_sha256='6'*64),
                    joint_intervention=dict(schema_version=1, kind='conditional_allocation_and_opening_trade',
                        execution_authority=False, set_sha256='1'*64, policy_frame_sha256='7'*64,
                        policy_sha256=str(8+i)*64, intervention_sha256=str(8+i)*64)))
            self.rows.append(dict(kind='conditional_comparison_validation', worlds_generated=0,
                execution_authority=False, accounting_scope=native.SCOPE, discount_rate=0,
                opening_trade=receipt['decision']['opening_trade'], provenance=receipt))

    def test_explicit_joint_pair_uses_existing_contract_without_weakening_fixed_pair(self):
        with self.assertRaises(ValueError):
            native.template(self.rows, self.design)
        packet = joint_native.template(self.rows, self.design)
        self.assertEqual(pair(packet, 'baseline', 'alternative'), ([], [], ['g']))
        a, b = packet['arms']
        self.assertEqual(a['provenance']['accounting'], b['provenance']['accounting'])
        self.assertNotEqual(a['provenance']['decision'], b['provenance']['decision'])

    def test_all_nonallocation_identities_stay_bound(self):
        for path, value in [
            (('engine', 'executable_sha256'), 'a'*64),
            (('household', 'inputs_sha256'), 'a'*64),
            (('compatibility', 'worlds', 'deck'), 'other'),
            (('scoring', 'tax_mode'), 'off'),
            (('binding', 'account_continuation'), []),
            (('decision', 'retirement_continuation'), {'different': True}),
            (('decision', 'params', 'expected_wealth_usd'), 2000),
            (('decision', 'params', 'spending'), 'tpaw'),
            (('decision', 'params', 'assumptions', 'gamma'), 2),
            (('decision', 'params', 'own_source', 'fingerprint'), 'a'*64),
            (('decision', 'params', 'own', 'income'), [3, 4]),
            (('decision', 'params', 'housing'), {'different_contract': True}),
            (('decision', 'params', 'shared'), [dict(until_month=13, held_stock=.2)]),
            (('decision', 'joint_intervention', 'policy_frame_sha256'), 'a'*64),
            (('decision', 'joint_intervention', 'set_sha256'), 'a'*64),
        ]:
            with self.subTest(path=path):
                changed = deepcopy(self.rows)
                target = changed[1]['provenance']
                for key in path[:-1]: target = target[key]
                target[path[-1]] = value
                with self.assertRaises(ValueError):
                    joint_native.template(changed, self.design)

    def test_nominal_accounting_is_part_of_the_unchanged_policy_frame(self):
        for row in self.rows:
            params = row['provenance']['decision']['params']
            params.update(schema_version=2, accounting=dict(schema_version=1,
                currency=dict(initial_cad_to_usd=.73, expected_us_inflation_annual=.02,
                              expected_ca_inflation_annual=.025),
                tax_tables=dict(opening_year=2026, opening_index=dict(us='1', ca='1'))))
        packet = joint_native.template(self.rows, self.design)
        self.assertEqual(pair(packet, 'baseline', 'alternative'), ([], [], ['g']))
        for section, key, value in [('currency', 'initial_cad_to_usd', .75),
                                    ('currency', 'expected_ca_inflation_annual', .03),
                                    ('tax_tables', 'opening_year', 2027)]:
            changed = deepcopy(self.rows)
            changed[1]['provenance']['decision']['params']['accounting'][section][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                joint_native.template(changed, self.design)
        for schema, accounting in [(1, {}), (2, None), (3, {}), (True, None)]:
            changed = deepcopy(self.rows)
            for row in changed:
                row['provenance']['decision']['params'].update(schema_version=schema, accounting=accounting)
            with self.subTest(schema=schema), self.assertRaisesRegex(ValueError, 'typed conditional'):
                joint_native.template(changed, self.design)

    def test_native_joint_receipt_and_declared_set_are_mandatory(self):
        for field in ('joint_intervention',):
            changed = deepcopy(self.rows)
            del changed[1]['provenance']['decision'][field]
            with self.assertRaises(ValueError): joint_native.template(changed, self.design)
        design = deepcopy(self.design)
        design.pop('scenario_inputs')
        with self.assertRaises(ValueError): joint_native.template(self.rows, design)
        for value in (True, -1, 1.1, float('nan')):
            changed = deepcopy(self.rows)
            changed[1]['provenance']['decision']['params']['shared'][0]['held_stock'] = value
            with self.assertRaises(ValueError): joint_native.template(changed, self.design)


if __name__ == '__main__':
    unittest.main()
