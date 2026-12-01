"""Composition transport does not own a second portfolio calculation."""
from datetime import date
import json
import pytest

from tools.facts.compositions import Store
from tools.trades.composition import prepare


def bundle(tmp_path):
    source = dict(provider='vanguard', page='https://example.invalid/vt', url='https://example.invalid/file',
                  min_published_weight=1, max_turnover=.2)
    store = Store(tmp_path, dict(schema_version=1, sources={'VT': source},
        policy=dict(max_checked_age_days=7, retry_after_days=1, max_holdings_age_days={'vanguard': 40})))
    stamp = '2026-10-01'
    raw = json.dumps({'latestEffectiveDate': stamp, stamp: {'equity': [
        dict(holdingName='Invented A', ticker='A', cusip='123456101', country='US', percentOfFunds=100)]}}).encode()
    store.ingest('VT', raw, date(2026, 10, 5))
    return store.freeze(['VT'], date(2026, 10, 5))


def test_shared_consumers_read_same_snapshot_without_mutable_cache(tmp_path):
    from tools.facts.exposures import composition_inputs
    frozen = bundle(tmp_path)
    funds, receipts = composition_inputs(None, {'VT': {}}, {}, date(2026, 10, 5), bundle=frozen)
    assert funds['VT']['rows'][0]['weight'] == 1
    assert receipts[0]['snapshot_id'] == frozen['snapshots']['VT']['content_sha256']
    with pytest.raises(ValueError, match='dependencies'):
        composition_inputs(None, {'MISSING': {}}, {}, date(2026, 10, 5), bundle=frozen)
    with pytest.raises(ValueError, match='configured source'):
        composition_inputs(None, {'VT': {'url': 'https://changed.invalid'}}, {}, date(2026, 10, 5), bundle=frozen)
    strict = dict(max_checked_age_days=7, max_holdings_age_days={'vanguard': 1})
    with pytest.raises(ValueError, match='Holdings are'):
        composition_inputs(None, {'VT': {}}, strict, date(2026, 10, 5), bundle=frozen)


def test_transport_binds_direct_identities_allocation_and_holdings(tmp_path):
    frozen = bundle(tmp_path)
    holdings = [dict(symbol='A', asset_class='Equity', value_usd='100')]
    rows = [dict(name='Invented A', ticker='A', cusip='123456101', country='US')]
    allocation = dict(equity='0.7', bond='0.3', reit='0', cash='0')
    def bind(h=holdings, r=rows, a=allocation):
        return prepare(frozen, h, r, a, today=date(2026, 10, 5), target_basis='published_fund', identity_basis='provider_and_estimated_v1')
    base = bind()
    assert base['request']['allocation'] == allocation
    assert bind(h=[dict(holdings[0], value_usd='101')])['request_id'] != base['request_id']
    assert bind(r=[dict(rows[0], cusip='999999101')])['request_id'] != base['request_id']
    assert bind(a=dict(allocation, equity='0.6', bond='0.4'))['request_id'] != base['request_id']
    with pytest.raises(ValueError):
        prepare(frozen, holdings, rows, allocation, today=date(2026, 10, 20), target_basis='published_fund', identity_basis='provider_and_estimated_v1')
    with pytest.raises(ValueError, match='Target fund'):
        prepare(frozen, holdings, rows, allocation, today=date(2026, 10, 5), target_fund='MISSING', target_basis='published_fund', identity_basis='provider_and_estimated_v1')


def test_readiness_and_projection_refuse_a_portfolio_that_leaves_its_target_basis_unstated():
    from tools.trades.composition import TARGET_BASES, stated
    from tools.trades.composition_readiness import inspect
    with pytest.raises(ValueError, match='Portfolio must state target_basis as one of: published_fund, '):
        stated(dict(target_fund='VT'), 'target_basis', TARGET_BASES)
    with pytest.raises(ValueError, match='Portfolio must state target_basis as one of: published_fund, '):
        inspect({}, dict(target_fund='VT'), master=None, binary=None, today=date(2026, 10, 5),
                identity_basis='identifiers_only_v1')
