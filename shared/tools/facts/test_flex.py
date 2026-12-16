"""Synthetic financial counterexamples for the one-report import contract."""
import copy
import json
from pathlib import Path
import tempfile
import unittest
import xml.etree.ElementTree as ET

import yaml

from activity import sha
from flex import normalize, write_bundle, verify_bundle
from flex_fixture import fixture
from import_report import activate


class FlexTest(unittest.TestCase):
    def setUp(self):
        tmp=tempfile.TemporaryDirectory(); self.addCleanup(tmp.cleanup)
        self.dir=Path(tmp.name); self.source=self.dir/'source.xml'; self.root=fixture(); self.save()

    def save(self):
        ET.ElementTree(self.root).write(self.source, encoding='utf-8')

    def test_one_source_reconciles_native_cash_wash_and_corporate_gains(self):
        pos, rea, audit=normalize(self.source)
        self.assertEqual(audit['reported_short_term'],'5')
        self.assertEqual(audit['reported_long_term'],'-20')
        self.assertEqual(audit['trade_pnl'],'-20')
        self.assertEqual(audit['wash_adjustments'],'20')
        self.assertEqual(audit['dividend_cash'],'5')
        self.assertIn(b'HoldingPeriodDateTime',rea)
        self.assertIn(b'CAD,10',pos)
        # Duplicate order views do not become extra sales.
        self.assertEqual(audit['sale_count'],1)

    def test_missing_evidence_and_financial_mismatches_stop(self):
        changes=[('.//AccountInformation','currency','CAD'),
                 ('.//OpenPosition','holdingPeriodDateTime',''),
                 ('.//Lot','quantity','3'), ('.//Lot','notes',''),
                 ('.//WashSale','fifoPnlRealized','21'),
                 ('.//CashTransaction','currency',''),
                 ('.//CashTransaction','amount','6'),
                 ('.//CorporateAction','fifoPnlRealized','6'),
                 ('.//ConversionRate','rate','.8'),
                 ('.//OpenPosition','accountId','different'),
                 ('.//OpenPosition','positionValue','NaN'),
                 ('.//OpenPosition','fifoPnlUnrealized','-101'),
                 ('.//FlexStatement','fromDate','20260901')]
        for selector,field,value in changes:
            with self.subTest(selector=selector,field=field):
                self.root=fixture();self.root.find(selector).set(field,value);self.save()
                with self.assertRaises(ValueError):normalize(self.source)

    def test_duplicate_execution_and_payment_ids_stop(self):
        for section, tag in [('Trades','Trade'),('CashTransactions','CashTransaction')]:
            self.root=fixture(); parent=self.root.find('.//'+section)
            parent.append(copy.deepcopy(parent.find(tag)));self.save()
            with self.assertRaises(ValueError):normalize(self.source)

    def test_replay_rejects_changed_source_and_changed_derivative_even_with_new_hash(self):
        m=write_bundle(self.source,self.dir/'bundle');verify_bundle(m)
        doc=json.loads(m.read_text());p=m.parent/doc['files']['realized']['path']
        p.write_bytes(p.read_bytes().replace(b'-20',b'-21'))
        doc['files']['realized']['sha256']=sha(p);m.write_text(json.dumps(doc))
        with self.assertRaisesRegex(ValueError,'differ'):verify_bundle(m)
        (m.parent/'Household_Snapshot.xml').write_text('changed')
        with self.assertRaisesRegex(ValueError,'changed'):verify_bundle(m)

    def test_entities_and_missing_sections_are_rejected(self):
        self.source.write_text('<!DOCTYPE x><FlexQueryResponse/>')
        with self.assertRaises(ValueError):normalize(self.source)
        self.root=fixture(); s=self.root.find('.//FlexStatement');s.remove(s.find('Trades'));self.save()
        with self.assertRaisesRegex(ValueError,'Trades'):normalize(self.source)

    def plan(self):
        config=self.dir/'config';config.mkdir()
        positions=config/'2026-10-02.positions.csv';positions.write_bytes(normalize(self.source)[0])
        basis={'as_of':'2026-09-04','lots_sha256':sha(positions),'provenance':'synthetic historical CAD estimate',
               'lots':[{'row':0,'symbol':'VTI','cad_per_usd':{'value':1.5,'low':1,'high':2,'provenance':'synthetic'}}]}
        (config/'basis.yaml').write_text(yaml.safe_dump(basis))
        plan=config/'household.yaml';plan.write_text('accounts:\n  - name: test\n    lots_file: 2026-10-02.positions.csv\n    opening_basis_file: basis.yaml\n')
        return plan

    def test_atomic_activation_is_idempotent_and_keeps_only_one_broker_source(self):
        plan=self.plan();original=plan.read_bytes()
        result=activate(self.source,plan,'test');self.assertFalse(result['written']);self.assertEqual(plan.read_bytes(),original)
        result=activate(self.source,plan,'test',True)
        bundle=Path(result['bundle']);self.assertTrue((bundle/'Household_Snapshot.xml').exists())
        doc=yaml.safe_load(plan.read_text());self.assertIn('broker_reports',doc['accounts'][0]['lots_file'])
        report=verify_bundle(bundle/'2026-10-02.activity.json')
        self.assertEqual(set(report['files']),{'statement','positions','realized'})
        self.assertEqual(activate(self.source,plan,'test',True)['status'],'already_active')

        # A previous installation wrote the same manifest with a different JSON format.
        manifest = bundle/'2026-10-02.activity.json'
        retained = json.dumps(report, separators=(',', ':')).encode()
        manifest.write_bytes(retained)
        plan.write_bytes(original)
        self.assertEqual(activate(self.source, plan, 'test', True)['status'], 'ready')
        self.assertEqual(manifest.read_bytes(), retained)

    def test_failed_basis_reconciliation_leaves_selection_unchanged(self):
        plan=self.plan();original=plan.read_bytes()
        r=self.root.find('.//OpenPosition');r.set('position','11');r.set('positionValue','990');self.save()
        with self.assertRaises(ValueError):activate(self.source,plan,'test',True)
        self.assertEqual(plan.read_bytes(),original)
        self.assertFalse((plan.parent/'broker_reports').exists())

    def test_frozen_study_keeps_the_complete_report_and_checks_its_evidence(self):
        from opening import rebase_references
        plan=self.plan();activate(self.source,plan,'test',True)
        doc=yaml.safe_load(plan.read_text()); output=self.dir/'study';output.mkdir()
        rebase_references(doc, plan, output)
        account=doc['accounts'][0]
        positions=output/account['lots_file']
        self.assertEqual(positions.name,'2026-10-02.positions.csv')
        manifest=positions.with_name('2026-10-02.activity.json')
        report=verify_bundle(manifest)
        self.assertTrue((manifest.parent/report['files']['statement']['path']).exists())
        # A frozen plan loads without reaching outside its own root.
        self.assertTrue((output/account['opening_basis_file']).is_file())
        (manifest.parent/'Household_Snapshot.xml').write_text('changed')
        with self.assertRaises(ValueError):
            rebase_references(doc,output/'household.yaml',self.dir/'another-study')


if __name__=='__main__':unittest.main()
