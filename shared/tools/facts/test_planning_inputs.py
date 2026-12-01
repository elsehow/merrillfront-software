"""Offline regression checks for financial input transformations."""
import argparse
import contextlib
import copy
import datetime as dt
import io
import json
from pathlib import Path
import tempfile
import unittest
import sys
import yaml
from decimal import Decimal

import basis
import balances
from opening import PlanLoader, rebase_references
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from tools.afford.stage_nogift import stage_assets


def chart(path, observations):
    stamps = [int(dt.datetime.fromisoformat(d).replace(tzinfo=dt.timezone.utc).timestamp()) for d in observations]
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps({'chart': {'result': [{'meta': {'currency': 'USD', 'symbol': 'VT' if path.name == 'VT-price-history.json' else path.stem},
        'timestamp': stamps, 'indicators': {'quote': [{'close': list(observations.values())}],
        'adjclose': [{'adjclose': [1] * len(stamps)}]}}]}}))


class InputsTest(unittest.TestCase):
    def test_balance_refresh_preserves_confirmed_retirement_terms(self):
        # This checks a text rewrite's preservation contract, not a real account.
        text = """accounts:
  - { name: Example Roth, type: roth_ira, balance: 100, currency: usd, retirement_facts: {provenance: invented, confirmed_on: 2020-01-01, nested: {keep: true}} }
  - { name: Example Employer, type: plan457b, balance: 200, currency: usd, retirement_facts: {provenance: invented, confirmed_on: 2020-01-02, nested: {keep: false}} }
"""
        before = yaml.safe_load(text)
        facts = {a['name']: a['retirement_facts'] for a in before['accounts']}
        lines = text.splitlines(keepends=True)
        updated = set()
        for i, line in enumerate(lines):
            match = balances.ACCOUNT_LINE.match(line)
            if match and match['name'] in facts:
                lines[i] = balances.rewrite_line(line, 'usd', Decimal('98765.43'), None)
                updated.add(match['name'])
        after = yaml.safe_load(''.join(lines))
        self.assertEqual(updated, set(facts))
        self.assertEqual(len(updated), 2)
        for account in after['accounts']:
            if account['name'] in facts:
                self.assertEqual(account['balance'], 98765.43)
                self.assertEqual(account['retirement_facts'], facts[account['name']])

    def test_prices_fx_and_actual_us_basis_have_distinct_roles(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            chart(root / 'VT-price-history.json', {'2003-01-03': 60, '2003-12-29': 80,
                '2012-04-29': 110, '2012-04-30': 120, '2013-09-03': 200,
                '2013-09-04': 999})  # unavailable at opening: must not use
            chart(root / 'native-history/ABC.json', {'2012-04-29': 90, '2012-04-30': 100})
            fx = {'observations': [{'d': d, 'FXUSDCAD': {'v': v}} for d,v in
                [('2012-04-29', '1.3'), ('2012-04-30', '1.4'), ('2013-08-31', '1.25')]]}
            (root / 'boc-usdcad.json').write_text(json.dumps(fx))
            lots = root / 'lots.csv'
            lots.write_text('Symbol,Quantity,PositionValue,CostBasisMoney,OpenDateTime,AssetClass\n'
                'ABC,10,2000,1500,20030103;120000,STK\n'
                'XYZ,20,2000,1000,20130831;120000,STK\n')
            original = lots.read_bytes()
            args = argparse.Namespace(sources=root, as_of='2013-09-04', out=root/'out', lots=lots, proxy_only=False, us_proxy_year=2003, ca_basis_date='2012-04-30')
            with contextlib.redirect_stdout(io.StringIO()):
                basis.build(args)
            sleeve = yaml.safe_load((args.out / 'equity-proxy.yaml').read_text())['equity']
            self.assertAlmostEqual(sleeve['us_per_usd']['value'], 0.3)
            self.assertAlmostEqual(sleeve['cad_per_usd']['value'], 0.84)
            imported = yaml.safe_load((args.out / 'ibkr-native-cad.yaml').read_text())
            self.assertEqual(imported['lots_sha256'], basis.sha(lots))
            self.assertAlmostEqual(imported['lots'][0]['cad_per_usd']['value'], 0.7)
            self.assertAlmostEqual(imported['lots'][1]['cad_per_usd']['value'], 0.625)
            self.assertNotIn('us_per_usd', imported['lots'][0])
            self.assertEqual(lots.read_bytes(), original)
            # Missing historical security data fails before publishing a partial bundle.
            (root / 'native-history/ABC.json').unlink()
            args.out = root / 'failed'
            with self.assertRaises(FileNotFoundError):
                basis.build(args)
            self.assertFalse(args.out.exists())
            # An explicit, sourced corporate-action proxy is required; it uses
            # the allocated US cost rather than inventing a basis-date trading price.
            exceptions = root / 'exceptions.yaml'
            exceptions.write_text('ABC: {method: reported_us_cost_at_fx, fx_date: "2012-04-30", high_market_multiple: 2, provenance: synthetic spin-off}\n')
            args.exceptions = exceptions
            with contextlib.redirect_stdout(io.StringIO()):
                basis.build(args)
            proxy = yaml.safe_load((args.out / 'ibkr-native-cad.yaml').read_text())['lots'][0]['cad_per_usd']
            self.assertAlmostEqual(proxy['value'], 1.05)
            self.assertEqual(proxy['low'], 0.0)
            self.assertAlmostEqual(proxy['high'], 2.8)
            self.assertEqual(lots.read_bytes(), original)

    def test_inline_assets_survive_staging_and_engine_yaml_booleans(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            plan = root / 'plan.yaml'
            plan.write_text('fx_risk: on\naccounts: [{lots_file: lots.csv, opening_basis_file: basis.yaml}]\n')
            (root / 'lots.csv').write_bytes(b'actual,broker,bytes\r\n')
            (root / 'basis.yaml').write_text('provenance: authored\n')
            loaded = yaml.load(plan.read_text(), Loader=PlanLoader)
            self.assertEqual(loaded['fx_risk'], 'on')
            self.assertIs(yaml.safe_load('flag: on')['flag'], True)  # loaders do not mutate PyYAML
            variant = copy.deepcopy(loaded)
            rebase_references(variant, plan, root/'stress')
            for field in ('lots_file', 'opening_basis_file'):
                before = root / loaded['accounts'][0][field]
                after = root / 'stress' / variant['accounts'][0][field]
                self.assertEqual(before.read_bytes(), after.read_bytes())
            with contextlib.redirect_stdout(io.StringIO()):
                stage_assets(str(plan), str(root/'corner'))
            self.assertEqual((root/'corner/basis.yaml').read_bytes(), (root/'basis.yaml').read_bytes())
            self.assertEqual((root/'corner/lots.csv').read_bytes(), (root/'lots.csv').read_bytes())


if __name__ == '__main__':
    unittest.main()
