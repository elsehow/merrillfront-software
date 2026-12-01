"""Invented evidence: collisions and names never become verified identities."""
from copy import deepcopy
from datetime import date
import json

import pytest

from tools.facts.compositions import Store, composition_book
from tools.facts.fund_identity_evidence import audit
from tools.trades.composition import prepare

TODAY = date(2026, 10, 28)


def fixture(tmp_path):
    source = dict(provider='vanguard', page='https://example.invalid/fund',
                  url='https://example.invalid/holdings', min_published_weight=1, max_turnover=.25)
    cache = Store(tmp_path, dict(schema_version=1, sources={'VT': source, 'NEW': source},
        policy=dict(max_checked_age_days=7, retry_after_days=1, max_holdings_age_days={'vanguard': 40})))
    reference = [
        ('A', 'Invented A', '123456101', 'US', 40),
        ('X', 'Invented X one', '234567101', 'US', 20),
        ('X', 'Invented X two', '345678101', 'US', 10),
        ('Y', 'Invented foreign Y', '456789101', 'CA', 10),
        ('ADR', 'Invented A', '987654101', 'US', 10),
        ('Z', 'Invented Z', '111111101', 'GB', 10),
    ]
    missing_ids = [
        ('A', 'Invented A', '', 'US', 60),
        ('X', 'Invented X', '', 'US', 20),
        ('Y', 'Invented foreign Y', '', 'US', 10),
        ('MISSING', 'Invented A', '', 'US', 10),
    ]
    for symbol, entries in [('VT', reference), ('NEW', missing_ids)]:
        rows = [dict(ticker=t, holdingName=n, cusip=c, country=country, percentOfFunds=w)
                for t, n, c, country, w in entries]
        cache.ingest(symbol, json.dumps({'latestEffectiveDate': '2026-10-26',
                     '2026-10-26': {'equity': rows}}).encode(), TODAY)
    return cache.freeze(['VT', 'NEW'], TODAY)


def test_audit_exposes_collision_country_and_name_evidence_without_confirming(tmp_path):
    bundle = fixture(tmp_path)
    result = audit(bundle, ['NEW'], today=TODAY)
    rows = {r['metadata']['ticker']: r for r in result['rows']}
    assert rows['A']['resolver_status'] == 'estimated_ticker_country'
    assert rows['A']['resolver_company'] == 'cusip-issuer:123456'
    assert all(not r['identifier_supported'] for r in rows.values())
    assert rows['X']['resolver_status'] == 'unresolved'
    assert {result['references'][c['reference_id']]['company'] for c in rows['X']['candidates']} == {
        'cusip-issuer:234567', 'cusip-issuer:345678'}
    assert rows['Y']['resolver_status'] == 'unresolved'
    assert 'ticker_other_or_missing_country' in rows['Y']['candidates'][0]['retrieved_by']
    assert rows['MISSING']['resolver_status'] == 'unresolved'
    assert {result['references'][c['reference_id']]['company'] for c in rows['MISSING']['candidates']} == {
        'cusip-issuer:123456', 'cusip-issuer:987654'}
    assert result['summaries']['NEW']['statuses'] == {
        'estimated_ticker_country': {'rows': 1, 'published_weight': '0.6'},
        'unresolved': {'rows': 3, 'published_weight': '0.4'}}


def test_audit_is_deterministic_and_binds_source_rows_and_reference_evidence(tmp_path):
    bundle = fixture(tmp_path)
    before = deepcopy(bundle)
    result = audit(bundle, ['NEW'], today=TODAY)
    assert audit(bundle, ['NEW'], today=TODAY) == result
    assert bundle == before
    assert result['bundle_id'] == bundle['content_sha256']
    assert all(r['snapshot_id'] == bundle['snapshots']['NEW']['content_sha256'] for r in result['rows'])
    assert all(e['snapshot_id'] == bundle['snapshots']['VT']['content_sha256']
               for ref in result['references'].values() for e in ref['evidence'])
    exact = audit(bundle, ['VT'], today=TODAY)
    assert all(r['identifier_supported'] for r in exact['rows'])
    for selection in ([], ['NEW', 'NEW'], ['ABSENT']):
        with pytest.raises(ValueError):
            audit(bundle, selection)
    with pytest.raises(ValueError, match='refresh check'):
        audit(bundle, ['NEW'], today=date(2026, 11, 10))


def test_identifier_only_policy_moves_estimates_to_native_unknown_without_rescaling(tmp_path):
    bundle = fixture(tmp_path)
    before = deepcopy(bundle)
    default, estimates = composition_book(bundle, identity_basis='provider_and_estimated_v1')
    strict, omitted = composition_book(bundle, identity_basis='identifiers_only_v1')
    assert default['funds']['NEW'] == {'cusip-issuer:123456': '0.6'}
    assert estimates and default['estimated_identity_symbols'] == ['NEW']
    assert strict['funds']['NEW'] == {}
    assert not omitted and strict['estimated_identity_symbols'] == []
    assert strict['funds']['VT'] == default['funds']['VT']
    assert strict['fund_coverage'] == default['fund_coverage']
    assert bundle == before
    direct = [dict(ticker='A', name='Invented A', country='US'),
              dict(ticker='DIRECT', name='Invented explicit', cusip='123456101', country='US')]
    strict, _ = composition_book(bundle, direct, identity_basis='identifiers_only_v1')
    assert strict['direct'] == {'DIRECT': 'cusip-issuer:123456'}


def test_transport_binds_identity_policy_even_when_the_input_book_is_unchanged(tmp_path):
    bundle = fixture(tmp_path)
    args = (bundle, [dict(symbol='NEW', asset_class='Equity', value_usd='1000')], [],
            dict(equity='1', bond='0', reit='0', cash='0'))
    default = prepare(*args, today=TODAY, target_basis='published_fund', identity_basis='provider_and_estimated_v1')
    strict = prepare(*args, today=TODAY, identity_basis='identifiers_only_v1', target_basis='published_fund')
    assert strict['identity_basis'] == 'identifiers_only_v1'
    assert strict['request_id'] != default['request_id']
    assert strict['request']['holdings'] == default['request']['holdings']
    assert strict['request']['allocation'] == default['request']['allocation']
    with pytest.raises(ValueError, match='identity basis'):
        prepare(*args, today=TODAY, identity_basis='confirm_all_tickers', target_basis='published_fund')
    # Only exact identifiers: books are equal, but the sealed policy still differs.
    from tools.trades.test_composition import bundle as exact_bundle
    exact_args = (exact_bundle(tmp_path/'exact'), *args[1:])
    default = prepare(*exact_args, today=date(2026, 10, 5), target_basis='published_fund', identity_basis='provider_and_estimated_v1')
    strict = prepare(*exact_args, today=date(2026, 10, 5), identity_basis='identifiers_only_v1', target_basis='published_fund')
    assert default['request'] == strict['request']
    assert default['content_sha256'] != strict['content_sha256']
