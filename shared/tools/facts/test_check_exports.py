"""Adding broker evidence must not break the canonical archive parser."""
import csv
from decimal import Decimal
from pathlib import Path
import tempfile
import unittest

import check


ACCOUNT = [['AccountId', 'BaseCurrency'], ['fixture', 'USD']]
CASH = [check.CASH_HEADER, ['BASE_SUMMARY', '2000', '2000', '0']]
LOTS = [check.POSITIONS_HEADER + ['CurrencyPrimary'],
        ['VTI', '10', '100', '1000', '900', '100', '20250101', 'STK', '', 'USD']]
FX = [check.FX_HEADER + ['ReportDate'], ['20261002', 'USD', 'CAD', '1.35', '20261002']]


class ExportSectionsTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / '2026-10-02.csv'

    def write(self, rows):
        with self.path.open('w', newline='') as handle:
            csv.writer(handle).writerows(rows)
        return self.path

    def test_account_information_between_sections_preserves_cash_lots_and_fx(self):
        for rows in (ACCOUNT + CASH + LOTS + FX,
                     CASH + ACCOUNT + LOTS + ACCOUNT + FX + ACCOUNT):
            with self.subTest(rows=rows):
                parsed = check.parse_positions(self.write(rows))
                self.assertEqual(parsed['errors'], [])
                self.assertEqual(check.lot_stats(parsed), (1, Decimal(1000), Decimal(2000)))
                self.assertEqual(parsed['fx_dates'], {'20261002'})
                self.assertEqual(parsed['fx'][('USD', 'CAD')], Decimal('1.35'))

    def test_account_information_does_not_mask_missing_required_sections(self):
        for rows in (ACCOUNT + LOTS + FX, CASH + ACCOUNT + FX, CASH + LOTS + ACCOUNT):
            with self.subTest(rows=rows):
                self.assertTrue(check.parse_positions(self.write(rows))['errors'])

    def test_ytd_account_metadata_and_extra_fields_preserve_trade_dates(self):
        header = check.REALIZED_HEADER + ['CurrencyPrimary', 'HoldingPeriodDateTime']
        row = ['VTI', '1', '20261001', '-1', '100', '100', '-1', 'USD', 'C',
               '90', '9', '20250101', 'USD', '20240101']
        result = check.parse_realized(self.write(ACCOUNT + [header, row] + ACCOUNT))
        self.assertEqual(result, {'trades': 1, 'max_trade_date': '20261001', 'errors': []})


if __name__ == '__main__':
    unittest.main()
