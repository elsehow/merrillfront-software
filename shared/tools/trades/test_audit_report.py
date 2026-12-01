"""Only consume native-valued tax diagnostics; never sum nominal years."""
import unittest
try:
    from .audit_report import assessed_tax
except ImportError:  # standalone unittest discovery
    from audit_report import assessed_tax

class AssessedTaxTests(unittest.TestCase):
    def test_native_today_dollars_are_used_even_when_nominal_totals_differ(self):
        kind, values = assessed_tax(dict(accounting='source_date_nominal',
            assessed_us_real_usd='10', assessed_ca_real_usd='20', ftc_real_usd='5',
            assessed_us_nominal_usd='100', assessed_ca_nominal_usd='200', ftc_nominal_usd='50'))
        self.assertEqual(kind, 'source_date_nominal')
        self.assertEqual(values, dict(us_remaining_usd=10., ca_remaining_usd=20., ftc_usd=5.))

    def test_missing_native_valuation_cannot_fall_back_to_nominal_dollars(self):
        with self.assertRaises(KeyError):
            assessed_tax(dict(accounting='source_date_nominal', assessed_us_nominal_usd='100'))
        with self.assertRaises(ValueError):
            assessed_tax(dict(accounting='unrecognized'))

    def test_legacy_diagnostics_remain_explicit_and_nonfinite_values_fail(self):
        row=dict(us_remaining_usd='10', ca_remaining_usd='20', ftc_usd='5')
        self.assertEqual(assessed_tax(row)[0], 'legacy_real')
        row['ftc_usd']='nan'
        with self.assertRaises(ValueError): assessed_tax(row)

if __name__ == '__main__': unittest.main()
