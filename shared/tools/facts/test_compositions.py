"""Invented holdings only: lifecycle, identity, integrity and invalidation."""
from copy import deepcopy
from datetime import date, timedelta
import json
import hashlib
import math
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from tools.comparison.contract import digest
from tools.facts.compositions import Store, composition_book, dependencies, load_bundle


TODAY = date(2026, 10, 5)


def catalog():
    source = dict(provider='vanguard', page='https://example.invalid/fund',
                  url='https://example.invalid/holdings', min_published_weight=.9, max_turnover=.25)
    return dict(schema_version=1, sources={'VT': source, 'OTHER': dict(source)},
                policy=dict(max_checked_age_days=7, retry_after_days=1,
                            max_holdings_age_days={'vanguard': 40}))


def raw(a=60, b=40, stamp='2026-10-01'):
    return json.dumps({'latestEffectiveDate': stamp, stamp: {'equity': [
        dict(holdingName='Invented A', ticker='A', percentOfFunds=a, cusip='123456101', country='US'),
        dict(holdingName='Invented B', ticker='B', percentOfFunds=b, cusip='654321101', country='JP'),
    ]}}).encode()


class MaintenanceTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.store = Store(self.temp.name, catalog())

    def seed(self):
        for symbol in catalog()['sources']:
            self.store.ingest(symbol, raw(), TODAY)

    def test_refresh_unchanged_does_not_invalidate_composition(self):
        self.seed()
        first = self.store.freeze(['VT', 'OTHER'], TODAY)
        check = self.store.ingest('VT', raw(), TODAY + timedelta(days=1))
        self.assertEqual(check['status'], 'unchanged')
        second = self.store.freeze(['OTHER', 'VT'], TODAY + timedelta(days=1))
        self.assertEqual(first['composition_id'], second['composition_id'])
        self.assertNotEqual(first['content_sha256'], second['content_sha256'])
        self.assertEqual(first['checks']['VT'], TODAY.isoformat())

    def test_changed_target_invalidates_but_frozen_bundle_stays_unchanged(self):
        self.seed()
        first = self.store.freeze(['VT'], TODAY)
        before = deepcopy(first)
        self.store.ingest('VT', raw(70, 30), TODAY)
        second = self.store.freeze(['VT'], TODAY)
        self.assertNotEqual(first['composition_id'], second['composition_id'])
        self.assertEqual(load_bundle(first)[0]['VT']['rows'][0]['weight'], .6)
        self.assertEqual(first, before)

    def test_bad_import_retains_accepted_and_blocks_fresh_freeze(self):
        self.seed()
        accepted = self.store.status(TODAY)['VT']['accepted']
        for data in (raw(101, 0), raw(60.00000001, 40), raw(-1, 100), raw(0, 0), raw(stamp='2026-10-06')):
            with self.assertRaises(ValueError):
                self.store.ingest('VT', data, TODAY)
        status = self.store.status(TODAY)['VT']
        self.assertEqual(status['accepted'], accepted)
        self.assertFalse(status['ready'])
        with self.assertRaisesRegex(ValueError, 'unavailable'):
            self.store.freeze(['VT'], TODAY)
        self.store.ingest('VT', raw(), TODAY)
        self.assertTrue(self.store.status(TODAY)['VT']['ready'])

    def test_invalid_source_payload_is_retained_for_diagnosis(self):
        raw = b'Invented provider error page'
        with self.assertRaises(ValueError):
            self.store.ingest('VT', raw, TODAY)
        attempt = self.store.status(TODAY)['VT']['last_attempt']
        self.assertEqual(attempt['raw_sha256'], hashlib.sha256(raw).hexdigest())
        self.assertEqual((Path(self.temp.name) / 'raw' / (attempt['raw_sha256'] + '.raw')).read_bytes(), raw)

    def test_malformed_payload_shapes_record_failure_and_block_freeze(self):
        self.seed()
        accepted = self.store.status(TODAY)['VT']['accepted']
        bad_payloads = [b'[]', b'null', json.dumps({
            'latestEffectiveDate': '2026-10-01',
            '2026-10-01': {'equity': [None]},
        }).encode()]
        for payload in bad_payloads:
            with self.subTest(payload=payload):
                with self.assertRaisesRegex(ValueError, 'Malformed composition payload'):
                    self.store.ingest('VT', payload, TODAY)
                status = self.store.status(TODAY)['VT']
                self.assertEqual(status['accepted'], accepted)
                self.assertFalse(status['ready'])
                self.assertEqual(status['last_attempt']['status'], 'failed')
                raw_hash = hashlib.sha256(payload).hexdigest()
                self.assertEqual(status['last_attempt']['raw_sha256'], raw_hash)
                self.assertEqual((Path(self.temp.name) / 'raw' / (raw_hash + '.raw')).read_bytes(), payload)
                with self.assertRaisesRegex(ValueError, 'unavailable'):
                    self.store.freeze(['VT'], TODAY)
        self.store.ingest('VT', raw(), TODAY)
        self.assertTrue(self.store.status(TODAY)['VT']['ready'])

    def test_malformed_refresh_does_not_interrupt_other_funds_or_retry_early(self):
        self.seed()
        later = TODAY + timedelta(days=7)
        # OTHER sorts first; its malformed response must not interrupt VT.
        payloads = iter([b'[]', raw()])
        self.assertEqual(self.store.refresh_due(later, lambda _: next(payloads)),
                         {'OTHER': 'failed', 'VT': 'unchanged'})
        self.assertFalse(self.store.status(later)['OTHER']['ready'])
        self.assertTrue(self.store.status(later)['VT']['ready'])
        self.assertEqual(self.store.refresh_due(later, lambda _: self.fail('Early retry')), {})
        self.assertEqual(self.store.refresh_due(later + timedelta(days=1), lambda _: raw()),
                         {'OTHER': 'unchanged'})
        self.assertTrue(self.store.status(later + timedelta(days=1))['OTHER']['ready'])

    def test_malformed_identifiers_do_not_interrupt_independent_refresh(self):
        self.seed()
        later = TODAY + timedelta(days=7)
        data = json.loads(raw())
        data['2026-10-01']['equity'][0]['cusip'] = ['123456101']
        payloads = iter([json.dumps(data).encode(), raw()])
        self.assertEqual(self.store.refresh_due(later, lambda _: next(payloads)),
                         {'OTHER': 'failed', 'VT': 'unchanged'})
        self.assertFalse(self.store.status(later)['OTHER']['ready'])
        self.assertTrue(self.store.status(later)['VT']['ready'])
        self.assertEqual(self.store.refresh_due(later, lambda _: self.fail('Early retry')), {})

    def test_large_change_requires_exact_pending_disposition(self):
        self.seed()
        accepted = self.store.status(TODAY)['VT']['accepted']
        check = self.store.ingest('VT', raw(10, 90), TODAY)
        self.assertEqual(check['status'], 'needs_review')
        self.assertEqual(self.store.status(TODAY)['VT']['accepted'], accepted)
        with self.assertRaises(ValueError):
            self.store.accept('VT', accepted, TODAY, 'Wrong version')
        self.store.accept('VT', check['snapshot'], TODAY, 'Invented rebalance confirmed')
        self.assertEqual(load_bundle(self.store.freeze(['VT'], TODAY))[0]['VT']['rows'][0]['weight'], .1)

    def test_acceptance_is_not_a_fresh_provider_check(self):
        self.seed()
        check = self.store.ingest('VT', raw(10, 90), TODAY)
        later = TODAY + timedelta(days=9)
        self.store.accept('VT', check['snapshot'], later, 'Reviewed synthetic change')
        self.assertEqual(self.store.status(later)['VT']['checked_on'], TODAY.isoformat())
        with self.assertRaises(ValueError):
            self.store.freeze(['VT'], later)

    def test_source_date_regression_is_quarantined(self):
        self.seed()
        self.assertEqual(self.store.ingest('VT', raw(stamp='2026-09-30'), TODAY)['status'], 'needs_review')

    def test_fresh_check_cannot_hide_old_holdings(self):
        self.store.ingest('VT', raw(stamp='2026-08-01'), TODAY)
        state = self.store.status(TODAY)['VT']
        self.assertTrue(any('Holdings are' in w for w in state['warnings']))
        self.assertFalse(state['ready'])

    def test_failed_sources_do_not_prevent_independent_refreshes(self):
        def fetch(url):
            raise OSError('Invented outage')
        self.assertEqual(self.store.refresh_due(TODAY, fetch), {'OTHER': 'failed', 'VT': 'failed'})
        self.assertEqual(self.store.refresh_due(TODAY, lambda _: self.fail('Retry storm')), {})
        tomorrow = TODAY + timedelta(days=1)
        self.assertEqual(self.store.refresh_due(tomorrow, lambda _: raw()), {'OTHER': 'updated', 'VT': 'updated'})

    def test_failed_update_retries_after_delay_even_with_recent_success(self):
        self.seed()
        with self.assertRaises(ValueError):
            self.store.ingest('VT', b'Invented broken response', TODAY)
        self.assertFalse(self.store.status(TODAY)['VT']['refresh_due'])
        self.assertTrue(self.store.status(TODAY + timedelta(days=1))['VT']['refresh_due'])

    def test_observation_dates_cannot_move_backwards(self):
        self.seed()
        accepted = self.store.status(TODAY)['VT']['accepted']
        with self.assertRaisesRegex(ValueError, 'backwards'):
            self.store.ingest('VT', raw(), TODAY - timedelta(days=1))
        self.assertEqual(self.store.status(TODAY)['VT']['accepted'], accepted)

    def test_development_cli_cannot_refresh_network_sources(self):
        from tools.facts import compositions
        source = Path(self.temp.name) / 'catalog.json'
        source.write_text(json.dumps(catalog()))
        with patch('sys.argv', ['compositions', 'refresh', '--catalog', str(source), '--store', self.temp.name]), \
             patch.dict(os.environ, {'MERRILLFRONT_MODE': 'demo'}), \
             patch.object(compositions.exposures, 'download', side_effect=AssertionError('Network accessed')):
            with self.assertRaises(SystemExit) as result:
                compositions.main()
        self.assertEqual(result.exception.code, 2)

    def test_frozen_dependencies_exclude_unrelated_missing_fund(self):
        self.store.ingest('VT', raw(), TODAY)
        self.assertEqual(set(load_bundle(self.store.freeze(['VT'], TODAY))[0]), {'VT'})
        with self.assertRaises(ValueError):
            self.store.freeze(['VT', 'OTHER'], TODAY)

    def test_catalog_change_requires_reimport(self):
        self.seed()
        changed = catalog()
        changed['sources']['VT']['url'] += '?new=1'
        store = Store(self.temp.name, changed)
        self.assertFalse(store.status(TODAY)['VT']['ready'])
        self.assertTrue(store.status(TODAY)['VT']['refresh_due'])

    def test_corrupt_raw_or_bundle_is_not_accepted(self):
        self.seed()
        bundle = self.store.freeze(['VT'], TODAY)
        bad = deepcopy(bundle)
        bad['snapshots']['VT']['fund']['rows'][0]['weight'] = .9
        with self.assertRaises(ValueError):
            load_bundle(bad)
        snapshot = bundle['snapshots']['VT']
        (Path(self.temp.name) / 'raw' / (snapshot['raw_sha256'] + '.raw')).write_bytes(b'corrupt')
        self.assertFalse(self.store.status(TODAY)['VT']['ready'])
        # Already frozen data remains independently verifiable and reproducible.
        self.assertEqual(load_bundle(bundle)[0]['VT']['published_weight'], 1)

    def test_expired_bundle_may_be_replayed_but_not_used_as_current(self):
        self.seed()
        bundle = self.store.freeze(['VT'], TODAY)
        load_bundle(bundle)
        with self.assertRaisesRegex(ValueError, 'refresh check'):
            load_bundle(bundle, TODAY + timedelta(days=8))

    def test_reuse_identity_resolution_and_keep_missing_weights(self):
        self.store.ingest('VT', raw(60, 35), TODAY)
        bundle = self.store.freeze(['VT'], TODAY)
        book, estimated = composition_book(bundle, [dict(name='Invented A B shares', ticker='A.B',
            cusip='123456202', country='US')], identity_basis='provider_and_estimated_v1')
        self.assertEqual(book['direct']['A.B'], 'cusip-issuer:123456')
        self.assertEqual(book['funds']['VT'], {'cusip-issuer:123456': '0.6', 'cusip-issuer:654321': '0.35'})
        self.assertEqual(estimated, [])

    def test_duplicate_security_and_foreign_download_rejected(self):
        value = json.loads(raw())
        value['2026-10-01']['equity'] = [dict(value['2026-10-01']['equity'][0], percentOfFunds=50)] * 2
        with self.assertRaisesRegex(ValueError, 'Duplicate'):
            self.store.ingest('VT', json.dumps(value).encode(), TODAY)
        with self.assertRaisesRegex(ValueError, 'registered'):
            self.store.ingest('VT', raw(), TODAY, url='https://other.invalid')

    def test_all_calculation_dependencies_change_the_key(self):
        self.seed()
        bundle = self.store.freeze(['VT'], TODAY)
        risk = digest('invented-risk')
        baseline = dependencies(bundle, {'A': 100}, {'equity': .7}, risk)
        for holdings, policy, model in [({'A': 101}, {'equity': .7}, risk),
                                        ({'A': 100}, {'equity': .6}, risk),
                                        ({'A': 100}, {'equity': .7}, digest('other-risk'))]:
            self.assertNotEqual(baseline, dependencies(bundle, holdings, policy, model))

    def test_existing_residual_calibration_consumes_and_binds_frozen_composition(self):
        import security_calibration
        # 32 equal invented weights are exactly representable, avoiding a
        # synthetic rounding remainder. No observed securities or prices.
        rows, positions = [], []
        prices = {}
        months = [date(2021 + (8 + i) // 12, (8 + i) % 12 + 1, 1).isoformat() for i in range(61)]
        for j in range(32):
            symbol, cusip = f'INVENTED{j}', f'{100000 + j}101'
            rows.append(dict(holdingName=symbol, ticker=symbol, cusip=cusip, country='US', percentOfFunds=3.125))
            positions.append(dict(description=symbol, symbol=symbol, cusip=cusip, issuerCountryCode='US',
                                  subCategory='COMMON', listingExchange='INVENTED', value_usd=100))
            prices[symbol] = {month: 100 * math.exp(.005 * i + .03 * math.sin((j + 1) * i * .2))
                              for i, month in enumerate(months)}
        prices['VT'] = {month: 100 * math.exp(.005 * i) for i, month in enumerate(months)}
        self.store.ingest('VT', json.dumps({'latestEffectiveDate': '2026-10-01',
            '2026-10-01': {'equity': rows}}).encode(), TODAY)
        frozen = self.store.freeze(['VT'], TODAY)
        root = Path(self.temp.name)
        history, sources, policy = [root / name for name in ('history.json', 'sources.json', 'policy.json')]
        history.write_text(json.dumps(dict(checked_on=TODAY.isoformat(), prices=prices)))
        sources.write_text(json.dumps({'VT': catalog()['sources']['VT']}))
        policy.write_text(json.dumps(catalog()['policy']))
        paths = {'MERRILLFRONT_FUND_SOURCES': sources, 'MERRILLFRONT_EXPOSURE_POLICY': policy}
        with patch.object(security_calibration.runtime, 'private_file', side_effect=paths.__getitem__), \
             patch.object(security_calibration, 'reported_positions', return_value={'invented': positions}), \
             patch.object(security_calibration, 'cache_path', side_effect=AssertionError('Mutable cache accessed')):
            model = security_calibration.calibrate(root / 'unused-plan', history, today=TODAY, composition_bundle=frozen)
        self.assertEqual(model['provenance']['composition_id'], frozen['composition_id'])
        self.assertEqual(model['provenance']['composition_bundle_id'], frozen['content_sha256'])
        self.assertEqual(model['securities']['VT'], [1.] * 60)
        self.assertEqual(model['provenance']['measured_issuer_count'], 32)


if __name__ == '__main__':
    unittest.main()
