"""Economic invariants and refusal cases for rolling basis snapshots."""
import csv
import contextlib
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import yaml
import check

from activity import sha
from refresh_basis import reconcile

HEADER = ['Symbol', 'Quantity', 'MarkPrice', 'PositionValue', 'CostBasisMoney',
          'FifoPnlUnrealized', 'OpenDateTime', 'AssetClass', 'HoldingPeriodDateTime']


def lot(symbol, cost, value, day='20250101'):
    return [symbol, '10', str(value / 10), str(value), str(cost), '0', day, 'STK', day]


class RefreshTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.old = self.write('old.csv', [lot('A', 100, 200), lot('B', 300, 400)])
        self.doc = {'as_of': '2026-09-04', 'provenance': 'Existing estimates.',
                    'lots_sha256': sha(self.old), 'lots': [
                        {'row': i, 'symbol': s, 'cad_per_usd':
                         {'value': 1.5, 'low': 1, 'high': 2, 'provenance': 'Original cost'}}
                        for i, s in enumerate(('A', 'B'))]}
        self.rule = {'effective_date': '2026-10-01', 'parent': 'A',
                     'outputs': {'A': 1, 'C': 1},
                     'method': 'broker_us_cost_weights_provisional_cad',
                     'source': 'https://example.org/issuer-action', 'provenance': 'Sourced action'}

    def write(self, name, rows):
        path = self.root / name
        with path.open('w', newline='') as f:
            csv.writer(f).writerows([HEADER, *rows])
        return path

    def run_refresh(self, rows, rules=()):
        new = self.write('new.csv', rows)
        return reconcile(self.doc, self.old, new, rules, '2026-09-04', '2026-10-02')

    def test_reorder_and_marks_preserve_absolute_cost_and_all_bounds(self):
        after, audit = self.run_refresh([lot('B', 300, 800), lot('A', 100, 100)])
        self.assertEqual(after['lots'][0]['symbol'], 'B')
        self.assertEqual(after['lots'][0]['cad_per_usd']['value'] * 800, 600)
        for k, total in [('low', 600), ('value', 900), ('high', 1200)]:
            self.assertAlmostEqual(float(audit['cad_totals_after'][k]), total)
        self.assertEqual(self.doc['lots'][0]['cad_per_usd']['value'], 1.5)

    def test_sourced_split_preserves_cost_with_different_market_prices(self):
        after, audit = self.run_refresh(
            [lot('C', 80, 500), lot('B', 300, 400), lot('A', 20, 50)], [self.rule])
        self.assertEqual(after['lots'][0]['cad_per_usd']['value'] * 500, 240)
        self.assertEqual(after['lots'][2]['cad_per_usd']['value'] * 50, 60)
        self.assertEqual(len(audit['corporate_actions']), 1)
        self.assertIn('Provisional CAD allocation', after['lots'][0]['cad_per_usd']['provenance'])

    def test_unapproved_split_wrong_cost_or_changed_holding_date_stops(self):
        rows = [lot('A', 20, 50), lot('C', 80, 500), lot('B', 300, 400)]
        with self.assertRaisesRegex(ValueError, 'Unexplained'):
            self.run_refresh(rows)
        rows[1][4] = '81'
        with self.assertRaisesRegex(ValueError, 'Unexplained'):
            self.run_refresh(rows, [self.rule])
        rows[1][4] = '80'
        rows[1][-1] = '20250102'
        with self.assertRaisesRegex(ValueError, 'Unexplained'):
            self.run_refresh(rows, [self.rule])

    def test_purchase_sale_ambiguity_and_tampered_basis_stop(self):
        for rows in ([lot('A', 100, 200)],
                     [lot('A', 100, 200), lot('B', 300, 400), lot('C', 50, 50)],
                     [lot('A', 100, 200), lot('A', 100, 200), lot('B', 300, 400)]):
            with self.assertRaises(ValueError):
                self.run_refresh(rows)
        self.doc['lots_sha256'] = 'tampered'
        with self.assertRaisesRegex(ValueError, 'hash/count'):
            self.run_refresh([lot('A', 100, 200), lot('B', 300, 400)])

    def test_action_cannot_be_reapplied_outside_its_date_window(self):
        self.rule['effective_date'] = '2026-08-01'
        with self.assertRaisesRegex(ValueError, 'Unexplained'):
            self.run_refresh([lot('A', 20, 50), lot('C', 80, 500), lot('B', 300, 400)], [self.rule])

    def test_duplicate_lots_require_equal_basis_not_just_equal_broker_identity(self):
        self.old = self.write('old.csv', [lot('A', 100, 200), lot('A', 100, 200)])
        self.doc['lots_sha256'] = sha(self.old)
        self.doc['lots'][1]['symbol'] = 'A'
        rows = [lot('A', 100, 400), lot('A', 100, 400)]
        after, _ = self.run_refresh(rows)
        self.assertEqual(after['lots'][1]['cad_per_usd']['value'], .75)
        self.doc['lots'][1]['cad_per_usd']['value'] = 1.6
        with self.assertRaisesRegex(ValueError, 'Ambiguous duplicate basis'):
            self.run_refresh(rows)

    def test_facts_gate_replays_and_detects_tampered_output(self):
        after, audit = self.run_refresh([lot('B', 300, 800), lot('A', 100, 100)])
        source = self.root / 'source.yaml'
        source.write_text(yaml.safe_dump(self.doc))
        output = self.root / 'ibkr-native-cad-2026-10-02.yaml'
        output.write_text(yaml.safe_dump(after))
        # These dates are only used for rule windows; there are no actions here.
        audit.update(source_basis='source.yaml', source_basis_sha256=sha(source),
                     previous_positions='old.csv', positions='new.csv', rules=[])
        output.with_suffix('.audit.json').write_text(json.dumps(audit))
        account = {'opening_basis_file': output.name}
        failures = []
        with patch.object(check, 'PLAN', self.root / 'household.yaml'), \
                patch.object(check, '_failures', failures), contextlib.redirect_stdout(io.StringIO()):
            # Replay uses the CSV names as date labels; keep provenance consistent.
            rebuilt, _ = reconcile(self.doc, self.old, self.root / 'new.csv', [], 'old.csv', 'new.csv')
            output.write_text(yaml.safe_dump(rebuilt))
            check.check_basis_snapshot(account, self.root / 'new.csv')
            self.assertEqual(failures, [])
            rebuilt['lots'][0]['cad_per_usd']['value'] += 1
            output.write_text(yaml.safe_dump(rebuilt))
            check.check_basis_snapshot(account, self.root / 'new.csv')
            self.assertIn('differs from replayed refresh', failures[0])


if __name__ == '__main__':
    unittest.main()
