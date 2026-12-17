"""Invented precise provider weights and excluded categories only."""
from datetime import date
from decimal import Decimal
import hashlib
import json

import pytest

from tools.facts.compositions import Store, composition_book
from tools.facts.exposures import parse
from tools.trades.composition import prepare

TODAY = date(2026, 10, 5)


def payload():
    return {'latestEffectiveDate': '2026-10-01', '2026-10-01': {
        'equity': [
            dict(holdingName='Invented A', ticker='A', cusip='123456101', country='US', percentOfFunds='60.12345'),
            dict(holdingName='Invented B', ticker='B', cusip='654321101', country='CA', percentOfFunds='30.00001'),
            dict(holdingName='Unweighted stock', ticker='U', percentOfFunds=''),
            dict(holdingName='Rounded zero stock', ticker='Z', percentOfFunds='0.00000'),
        ],
        'shortTermReserves': [dict(percentOfFunds='10'), dict(percentOfFunds='-1')],
        'derivatives': [dict(percentOfFunds='0.87654'), dict(percentOfFunds='')],
        # These overlapping views MUST NOT be summed again.
        'shortTermReservesMoneyMarket': [dict(percentOfFunds=999)],
        'allocationToUnderlyingFunds': [dict(percentOfFunds=999)],
    }}


def bundle(tmp_path):
    source = dict(provider='vanguard', page='https://example.invalid/fund',
                  url='https://example.invalid/holdings', min_published_weight=.9, max_turnover=.25)
    store = Store(tmp_path, dict(schema_version=1, sources={'VT': source},
        policy=dict(max_checked_age_days=7, retry_after_days=1, max_holdings_age_days={'vanguard': 40})))
    store.ingest('VT', json.dumps(payload()).encode(), TODAY)
    return store.freeze(['VT'], TODAY)


def test_exact_weights_missing_zeros_and_signed_diagnostics_are_separate(tmp_path):
    fund = parse('vanguard', json.dumps(payload()).encode())
    assert len(fund['rows']) == 2
    assert [r['weight_decimal'] for r in fund['rows']] == ['0.6012345', '0.3000001']
    assert fund['coverage'] == dict(published_equity_weight='0.9012346',
        unweighted_equity_rows=1, zero_weight_equity_rows=1,
        reported_categories={
            'short_term_reserves': dict(reported_weight='0.09', rows=2, unweighted_rows=0),
            'derivatives': dict(reported_weight='0.0087654', rows=2, unweighted_rows=1),
        })
    book, estimates = composition_book(bundle(tmp_path), identity_basis='provider_and_estimated_v1')
    assert estimates == []
    assert book['funds']['VT'] == {'cusip-issuer:123456': '0.6012345', 'cusip-issuer:654321': '0.3000001'}
    assert sum(map(Decimal, book['funds']['VT'].values())) == Decimal('0.9012346')
    assert book['fund_coverage']['VT'] == fund['coverage']


def test_absent_stock_percentage_is_an_unquantified_gap_not_zero():
    data = payload()
    del data['2026-10-01']['equity'][2]['percentOfFunds']
    fund = parse('vanguard', json.dumps(data).encode())
    assert fund['coverage']['unweighted_equity_rows'] == 1
    assert fund['coverage']['published_equity_weight'] == '0.9012346'


def test_target_policy_changes_request_identity_but_never_source_book(tmp_path):
    frozen = bundle(tmp_path)
    args = (frozen, [dict(symbol='VT', asset_class='Equity', value_usd='1000')], [],
            dict(equity='1', bond='0', cash='0', reit='0'))
    original = prepare(*args, today=TODAY, target_basis='published_fund', identity_basis='provider_and_estimated_v1')
    stock = prepare(*args, today=TODAY, target_basis='published_stock_only_v1', identity_basis='provider_and_estimated_v1')
    assert original['request_id'] != stock['request_id']
    assert original['request']['book'] == stock['request']['book']
    assert stock['request']['schema_version'] == 2
    assert stock['request']['book']['fund_coverage']['VT']['unweighted_equity_rows'] == 1
    with pytest.raises(ValueError, match='target basis'):
        prepare(*args, today=TODAY, target_basis='normalize_matched_companies', identity_basis='provider_and_estimated_v1')


@pytest.mark.parametrize('bad', ['NaN', 'Infinity', '-1', '100.000000001',
    '100.00000000000000000000000001', '0.000000000000000000000000001', '1e999999999'])
def test_invalid_or_overfull_stocks_are_not_repaired(bad):
    data = payload()
    data['2026-10-01']['equity'] = [dict(holdingName='Invented', ticker='I', percentOfFunds=bad)]
    with pytest.raises(ValueError):
        parse('vanguard', json.dumps(data).encode())


def test_smallest_native_weight_and_company_aggregation_preserve_precision(tmp_path):
    from tools.facts.exposures import exact_weight_sum
    data = payload()
    data['2026-10-01']['equity'] = [dict(holdingName='Invented', percentOfFunds='0.00000000000000000000000001')]
    assert parse('vanguard', json.dumps(data).encode())['rows'][0]['weight_decimal'] == '1E-28'
    assert exact_weight_sum([Decimal('1'), Decimal('1e-28')]) > 1


def test_nonfinite_category_cannot_make_a_ready_snapshot(tmp_path):
    frozen = bundle(tmp_path)
    store = Store(tmp_path, dict(schema_version=1, sources={'VT': frozen['snapshots']['VT']['source']}, policy=frozen['policy']))
    data = payload()
    data['2026-10-01']['derivatives'] = [dict(percentOfFunds='NaN')]
    with pytest.raises(ValueError, match='Non-finite'):
        store.ingest('VT', json.dumps(data).encode(), TODAY)
    assert not store.status(TODAY)['VT']['ready']
    with pytest.raises(ValueError, match='unavailable'):
        store.freeze(['VT'], TODAY)


@pytest.mark.parametrize('field', ['holdingName', 'ticker', 'cusip', 'sedol', 'country'])
@pytest.mark.parametrize('value', [[], {}, 123456101, True])
def test_malformed_constituent_metadata_retains_failure_and_blocks_freeze(tmp_path, field, value):
    frozen = bundle(tmp_path)
    store = Store(tmp_path, dict(schema_version=1, sources={'VT': frozen['snapshots']['VT']['source']}, policy=frozen['policy']))
    accepted = store.status(TODAY)['VT']['accepted']
    data = payload()
    data['2026-10-01']['equity'][0][field] = value
    raw = json.dumps(data).encode()
    with pytest.raises(ValueError, match='metadata'):
        store.ingest('VT', raw, TODAY)
    status = store.status(TODAY)['VT']
    assert status['accepted'] == accepted
    assert not status['ready']
    assert status['last_attempt']['status'] == 'failed'
    raw_hash = hashlib.sha256(raw).hexdigest()
    assert status['last_attempt']['raw_sha256'] == raw_hash
    assert (tmp_path / 'raw' / (raw_hash + '.raw')).read_bytes() == raw
    with pytest.raises(ValueError, match='unavailable'):
        store.freeze(['VT'], TODAY)


def test_null_optional_identifiers_remain_unknown_instead_of_inventing_ids():
    data = payload()
    data['2026-10-01']['equity'][0].update(ticker=None, cusip=None, sedol=None, country=None)
    row = parse('vanguard', json.dumps(data).encode())['rows'][0]
    assert all(row[key] == '' for key in ('ticker', 'cusip', 'sedol', 'country'))
    assert row['weight_decimal'] == '0.6012345'
