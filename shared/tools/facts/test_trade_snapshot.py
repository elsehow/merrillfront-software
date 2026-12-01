import datetime as dt
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
import yaml
from trade_snapshot import prepare, amount, input_revision
from opening import PlanLoader


class SnapshotTests(unittest.TestCase):
    def test_advances_forecast_preserves_unknown_paid_tax_and_replaces_broker_totals(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp)
            (root/'lots.csv').write_text('fixture source bytes')
            (root/'basis.yaml').write_text('as_of: 2026-09-04\nprovenance: fixture\nlots: []\n')
            plan=dict(evaluation_date=dt.date(2026,9,4),accounts=[dict(name='broker',owner='a',lots_file='lots.csv',opening_basis_file='basis.yaml')],
                income=[dict(name='salary',member='a',amount_per_yr=120000,tax_character='employment_salary',currency='cad')],
                opening_tax_year=dict(as_of=dt.date(2026,9,4),provenance='fixture',income=[
                    dict(member='a',tax_character=char,usd=amount(v,note),cad=amount(v*1.4,note)) for char,v,note in [
                        ('employment_salary',60000,'estimated payroll'),('stcg',-100,'IBKR'),('ltcg',500,'IBKR'),
                        ('ordinary_interest',500,'IBKR dividend'),('ordinary_interest',50,'IBKR broker interest')]],
                    tax_paid_usd=dict(value=0,low=0,high=10000,provenance='unknown'),tax_paid_cad={},
                    remaining_income={'salary':amount(40000,'authored future pay')}))
            source=root/'plan.yaml'
            source.write_text(yaml.safe_dump(plan))
            before=source.read_bytes()
            revision=input_revision(source)
            report=dict(period_start='2026-01-01',report_date='2026-10-02',cad_usd='0.75',
                reported_short_term='-200',reported_long_term='600',dividend_cash='700',
                cash_report={'USD':{'Broker Interest Paid and Received':'60'},'CAD':{'Broker Interest Paid and Received':'20'}})
            with patch('trade_snapshot.verify_bundle',return_value=report):
                meta=prepare(source,'broker','2026-10-05',root/'out')
            staged=yaml.load(Path(meta['plan']).read_text(),Loader=PlanLoader)
            opening=staged['opening_tax_year']
            consumed=40000*31/119
            self.assertAlmostEqual(opening['remaining_income']['salary']['value'],40000-consumed)
            self.assertAlmostEqual(opening['income'][0]['cad']['value'],84000+consumed)
            self.assertEqual(opening['tax_paid_usd'],plan['opening_tax_year']['tax_paid_usd'])
            self.assertEqual([r['usd']['value'] for r in opening['income'][1:]],[-200,600,700,75])
            self.assertEqual(source.read_bytes(),before)
            self.assertEqual(input_revision(source),revision)
            basis=yaml.safe_load((root/'out'/staged['accounts'][0]['opening_basis_file']).read_text())
            self.assertEqual(basis['as_of'],dt.date(2026,10,5))
            self.assertEqual(yaml.safe_load((root/'basis.yaml').read_text())['as_of'],dt.date(2026,9,4))
            (root/'basis.yaml').write_text((root/'basis.yaml').read_text()+'# changed source fact\n')
            self.assertNotEqual(input_revision(source),revision)
            with self.assertRaisesRegex(ValueError,'same tax year'):
                prepare(source,'broker','2027-01-01',root/'invalid')


if __name__=='__main__': unittest.main()
