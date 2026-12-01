"""Financial counterexamples for the activity statement ingestion contract."""
import csv
from decimal import Decimal as D
import io
import json
from pathlib import Path
import tempfile
import unittest

from activity import normalize, previous_lots, rebase_basis, sha, verify_bundle, write_bundle


def fixture(root):
    # This compact fixture includes duplicate Order/Trade views, an adjusted LT
    # close whose acquisition date alone looks ST, an explicit ST wash reversal,
    # and a summary-only capital gain. Forex must never become stock ST gain.
    rows = [
        ['Statement', 'Data', 'Period', 'January 1, 2026 - September 4, 2026'],
        ['Account Information', 'Data', 'Base Currency', 'USD'],
        ['Open Positions', 'Header', 'DataDiscriminator', 'Asset Category', 'Currency', 'Symbol', 'Open', 'Quantity', 'Mult', 'Cost Price', 'Cost Basis', 'Close Price', 'Value', 'Unrealized P/L', 'Code'],
        ['Open Positions', 'Data', 'Summary', 'Stocks', 'USD', 'ETF', '-', '10', '1', '90', '900', '120', '1200', '300', ''],
        ['Open Positions', 'Data', 'Lot', 'Stocks', 'USD', 'ETF', '2026-02-01', '10', '', '90', '900', '120', '1200', '300', 'ST'],
        ['Realized & Unrealized Performance Summary', 'Header', 'Asset Category', 'Symbol', 'Cost Adj.', 'Realized S/T Profit', 'Realized S/T Loss', 'Realized L/T Profit', 'Realized L/T Loss', 'Realized Total'],
        ['Realized & Unrealized Performance Summary', 'Data', 'Stocks', 'ETF', '0', '0', '-80', '50', '0', '-30'],
        ['Realized & Unrealized Performance Summary', 'Data', 'Stocks', 'EVENT', '0', '0', '0', '10', '0', '10'],
        ['Realized & Unrealized Performance Summary', 'Data', 'Total', '', '0', '0', '-80', '60', '0', '-20'],
        ['Realized & Unrealized Performance Summary', 'Data', 'Forex', 'CAD', '0', '7', '0', '0', '0', '7'],
        ['Trades', 'Header', 'DataDiscriminator', 'Asset Category', 'Currency', 'Symbol', 'Date/Time', 'Exchange', 'Quantity', 'T. Price'],
    ]
    for kind in ('Order', 'Trade'):
        rows.append(['Trades', 'Data', kind, 'Stocks', 'USD', 'ETF', '2026-03-01, 12:00:00', '', '-2', '100', '100', '200', '0', '-230', '-30', '0', 'C'])
    rows += [
        ['Trades', 'Data', 'ClosedLot', 'Stocks', 'USD', 'ETF', '2026-01-01', '', '1', '', '', '', '', '200', '-100', '', 'ST'],
        ['Trades', 'Data', 'ClosedLot*', 'Stocks', 'USD', 'ETF', '2025-12-01', '', '1', '', '', '', '', '50', '50', '', 'LT'],
        ['Trades', 'Data', 'WashSale', 'Stocks', 'USD', 'ETF', '2026-03-02', '', '1', '', '', '', '', '', '20', '', 'ST'],
        ['Dividends', 'Data', 'USD', '2026-03-02', 'ETF(ISIN) Cash Dividend USD 0.5 per Share (Ordinary Dividend)', '5', ''],
    ]
    for cur, ending in [('USD', '100'), ('CAD', '10'), ('Base Currency Summary', '107')]:
        for key, value in [('Ending Cash', ending), ('Ending Settled Cash', ending), ('Dividends', '5' if cur != 'CAD' else '0'), ('Broker Interest Paid and Received', '2')]:
            rows.append(['Cash Report', 'Data', key, cur, value])
    source = root / 'statement.csv'
    with source.open('w', newline='') as f:
        csv.writer(f).writerows(rows)
    prior = root / 'prior.csv'
    prior.write_text('Symbol,Quantity,MarkPrice,PositionValue,CostBasisMoney,FifoPnlUnrealized,OpenDateTime,AssetClass,HoldingPeriodDateTime\nETF,10,100,1000,900,100,20260201,STK,20260101\n')
    return source, prior


class ActivityTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.source, self.prior = fixture(self.root)

    def test_broker_character_wash_and_summary_scope_are_distinct(self):
        pos, rea, audit = normalize(self.source, self.prior)
        self.assertEqual(audit['sale_count'], 1)
        self.assertEqual(audit['closed_lot_count'], 2)
        self.assertEqual(D(audit['trade_pnl']), -30)
        self.assertEqual(D(audit['wash_adjustments']), 20)
        self.assertEqual(D(audit['reported_short_term']), -80)
        self.assertEqual(D(audit['reported_long_term']), 60)
        self.assertEqual(D(audit['forex_pnl']), 7)
        self.assertEqual(audit['summary_only'], [dict(symbol='EVENT', short_term='0', long_term='10')])
        self.assertIn(b'20260201,STK,20260101', pos)
        self.assertIn(b'unknown', rea)  # ordinary dividend wording is not tax qualification
        self.assertNotIn(b',Order,', rea)

    def test_tampered_source_or_manifest_cannot_reuse_derivatives(self):
        p = write_bundle(self.source, self.prior, self.root)
        verify_bundle(p)
        doc = json.loads(p.read_text()); doc['reported_long_term'] = '999'
        p.write_text(json.dumps(doc))
        with self.assertRaisesRegex(ValueError, 'audit differs'):
            verify_bundle(p)
        write_bundle(self.source, self.prior, self.root)
        self.source.write_text(self.source.read_text() + '\n')
        with self.assertRaisesRegex(ValueError, 'hash mismatch'):
            verify_bundle(p)

    def test_missing_wash_or_changed_traded_symbol_summary_is_rejected(self):
        original = self.source.read_text()
        self.source.write_text('\n'.join(s for s in original.splitlines() if 'WashSale' not in s))
        with self.assertRaisesRegex(ValueError, 'wash adjustments disagree'):
            normalize(self.source, self.prior)
        self.source.write_text(original.replace('-80', '-79').replace('-30\n', '-29\n'))
        with self.assertRaises(ValueError):
            normalize(self.source, self.prior)

    def test_changed_inventory_and_currency_require_reconciliation(self):
        original = self.source.read_text()
        self.source.write_text(original.replace('Base Currency,USD', 'Base Currency,CAD'))
        with self.assertRaisesRegex(ValueError, 'USD base'):
            normalize(self.source, self.prior)
        self.source.write_text(original.replace('2026-02-01,10', '2026-02-01,11'))
        with self.assertRaisesRegex(ValueError, 'lot identity'):
            normalize(self.source, self.prior)

    def test_quote_refresh_preserves_absolute_cad_cost_for_every_stress(self):
        pos, _, _ = normalize(self.source, self.prior)
        current = self.root / 'positions.csv'; current.write_bytes(pos)
        before = {'lots_sha256': sha(self.prior), 'lots': [{'symbol': 'ETF', 'cad_per_usd': {'value': 1.4, 'low': 1.2, 'high': 1.6}}]}
        after = rebase_basis(before, self.prior, current)
        for key, cost in [('value', 1400), ('low', 1200), ('high', 1600)]:
            self.assertAlmostEqual(after['lots'][0]['cad_per_usd'][key]*1200, cost)
        self.assertEqual(before['lots'][0]['cad_per_usd']['value'], 1.4)


if __name__ == '__main__':
    unittest.main()
