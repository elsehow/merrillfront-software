"""History extraction must not invent identity, capacity or broader coverage."""
import copy
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
from types import SimpleNamespace
import xml.etree.ElementTree as ET

from acquisition_history import extract, reconcile_bundle
from flex import write_bundle, verify_bundle
from test_flex import fixture


class AcquisitionHistoryTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.xml = fixture()

    def bundle(self):
        source = self.root / 'input.xml'
        ET.ElementTree(self.xml).write(source, encoding='utf-8')
        return write_bundle(source, self.root / 'bundle')

    def test_reported_quantity_is_not_remaining_quantity_and_ids_are_distinct(self):
        position = self.xml.find('.//OpenPosition')
        position.set('originatingTransactionID', 'tx-buy')
        position.set('originatingOrderID', 'order-buy')
        position.set('openDateTime', '20260102')
        buy = copy.deepcopy(self.xml.find('.//Trade'))
        buy.attrib.update(tradeID='execution-buy', transactionID='tx-buy', ibOrderID='order-buy',
                          tradeDate='20260102', quantity='12.125', openCloseIndicator='O',
                          fifoPnlRealized='0', cost='1091.25', proceeds='-1091.25')
        self.xml.find('.//Trades').append(buy)
        manifest = self.bundle()
        before = {p.name: p.read_bytes() for p in manifest.parent.iterdir()}
        result = extract(manifest)
        self.assertEqual(len(result['executions']), 2)  # Order/lot/wash aren't executions.
        purchase = result['executions'][1]
        self.assertEqual(purchase['signed_quantity'], '12.125')
        self.assertEqual(purchase['trade_id'], 'execution-buy')
        self.assertEqual(purchase['transaction_id'], 'tx-buy')
        self.assertEqual(result['open_positions'][0]['remaining_quantity'], '10')
        self.assertEqual(result['open_positions'][0]['originating_transaction_id'], 'tx-buy')
        self.assertEqual(before, {p.name: p.read_bytes() for p in manifest.parent.iterdir()})

    def test_missing_identity_and_history_are_not_attested(self):
        result = extract(self.bundle())
        self.assertIsNone(result['executions'][0]['transaction_id'])
        self.assertIsNone(result['executions'][0]['security']['conid'])
        self.assertIsNone(result['open_positions'][0]['originating_transaction_id'])
        self.assertEqual(result['coverage']['scope'], 'reported_account_only')
        self.assertEqual(result['coverage']['from_date'], '2026-01-01')
        self.assertEqual(result['coverage']['through_date'], '2026-10-02')
        self.assertEqual(result['reconciliation'], {'status': 'not_reconciled', 'replacement_capacity': None})

    def test_adjustments_transfers_and_cash_are_separate_evidence(self):
        ET.SubElement(self.xml.find('.//Transfers'), 'Transfer', accountId='fixture',
                      currency='USD', reportDate='20260301', quantity='7', symbol='VTI')
        result = extract(self.bundle())
        self.assertEqual([r['record_type'] for r in result['trade_adjustments']], ['Lot', 'WashSale'])
        self.assertTrue(all(r['parent_trade_id'] == 'one' for r in result['trade_adjustments']))
        self.assertEqual(len(result['corporate_actions']), 1)
        self.assertEqual(len(result['transfers']), 1)
        self.assertEqual(len(result['cash_transactions']), 3)
        self.assertEqual(len(result['executions']), 1)  # Cash dividend isn't a DRIP purchase.

    def test_changed_derivative_is_rejected(self):
        manifest = self.bundle()
        audit = json.loads(manifest.read_text())
        (manifest.parent / audit['files']['positions']['path']).write_text('tampered')
        with self.assertRaises(ValueError):
            extract(manifest)

    def test_consumed_xml_is_rechecked_after_bundle_verification(self):
        manifest = self.bundle()
        def change_after_verify(path, **options):
            audit = verify_bundle(path, **options)
            (path.parent / audit['files']['statement']['path']).write_text('<changed/>')
            return audit
        with patch('acquisition_history.verify_bundle', side_effect=change_after_verify):
            with self.assertRaisesRegex(ValueError, 'changed after verification'):
                extract(manifest)

    def native_reply(self, payload):
        report = json.loads(payload)
        return dict(schema_version=1, kind='reported_acquisition_inventory',
                    input_sha256=hashlib.sha256(payload).hexdigest(),
                    source_statement_sha256=report['source']['statement_sha256'],
                    source_positions_sha256=report['source']['positions_sha256'],
                    coverage=report['coverage'], execution_authority=False,
                    tax_eligibility_evaluated=False)

    def test_native_transport_rejects_a_different_input_or_authority(self):
        manifest = self.bundle()
        engine = self.root/'synthetic-engine'
        engine.write_bytes(b'synthetic, never executed')
        for key,value in [('input_sha256','0'*64), ('execution_authority',True),
                          ('tax_eligibility_evaluated',True)]:
            def reply(*args, **kwargs):
                result = self.native_reply(kwargs['input'])
                result[key] = value
                return SimpleNamespace(stdout=json.dumps(result).encode())
            with patch('acquisition_history.subprocess.run', side_effect=reply):
                with self.assertRaisesRegex(ValueError, 'differs from its supplied evidence'):
                    reconcile_bundle(manifest, engine)

    def test_changed_engine_or_original_source_invalidates_native_inventory(self):
        manifest = self.bundle()
        engine = self.root/'synthetic-engine'
        engine.write_bytes(b'synthetic, never executed')
        def changed_engine(*args, **kwargs):
            engine.write_bytes(b'changed')
            return SimpleNamespace(stdout=json.dumps(self.native_reply(kwargs['input'])).encode())
        with patch('acquisition_history.subprocess.run', side_effect=changed_engine):
            with self.assertRaisesRegex(ValueError, 'changed during reconciliation'):
                reconcile_bundle(manifest, engine)
        def changed_source(*args, **kwargs):
            audit = json.loads(manifest.read_text())
            (manifest.parent/audit['files']['statement']['path']).write_text('<changed/>')
            return SimpleNamespace(stdout=json.dumps(self.native_reply(kwargs['input'])).encode())
        with patch('acquisition_history.subprocess.run', side_effect=changed_source):
            with self.assertRaises(ValueError):
                reconcile_bundle(manifest, engine)


if __name__ == '__main__':
    unittest.main()
