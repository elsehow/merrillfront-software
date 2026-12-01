"""Whatever a provider sends, the parser answers with holdings or a ValueError.

Twice a payload shape escaped as TypeError or AttributeError past a caller's
`except` tuple, so no failure receipt was written and the refresh of the
remaining funds stopped. Invented payloads only.
"""
from datetime import date
import hashlib
import json

from hypothesis import given, settings, strategies as st
import pytest

from tools.facts import exposures

TODAY = date(2026, 10, 5)
SOURCES = {
    'OTHER': dict(provider='vanguard', page='https://example.invalid/other', url='https://example.invalid/other.json'),
    'VT': dict(provider='vanguard', page='https://example.invalid/vt', url='https://example.invalid/vt.json'),
}
VANGUARD = [
    {'latestEffectiveDate': '2026-10-01', '2026-10-01': {
        'equity': [dict(holdingName='Invented A', ticker='A', percentOfFunds=60, cusip='123456101',
                        country='US', marketValue=10)],
        'derivatives': [dict(percentOfFunds=1)]}},
    {'holdingDetails': {'asOfDate': '10/01/2026', 'equityHoldings': [
        dict(securityLongDescription='Invented A', ticker='A', marketValuePercentage='60',
             marketValue='10', marketValueBaseCurrency='$10', cusip='123456101')],
        'shortTermReservesHoldings': [dict(marketValuePercentage='1')]}},
    {'size': 1, 'asOfDate': '2026-10-01T00:00:00', 'fund': {'entity': [
        dict(type='portfolioHolding', asOfDate='2026-10-01T00:00:00', longName='Invented A',
             ticker='A', percentWeight='60', marketValue=10)]}},
]
TABLES = {
    'ishares': ('Fund\nFund Holdings as of,"Oct 02, 2026"\n\nTicker,Name,Sector,Asset Class,Weight (%),Location\n'
                'EX,Invented,Technology,Equity,40,United States\nUSD,Cash,Cash,Cash,60,United States\n'),
    'schwab': ('As-Of-Date,Symbol,Percent of Assets,Name,Country,Sector\n'
               '2026-10-02,EX,40,Invented,US,Technology\n2026-10-02,USD,60,Cash,US,Cash\n'),
}
json_values = st.recursive(
    st.none() | st.booleans() | st.integers() | st.floats(allow_nan=False, allow_infinity=False) | st.text(max_size=12),
    lambda inner: st.lists(inner, max_size=3) | st.dictionaries(st.text(max_size=6), inner, max_size=3),
    max_leaves=6)


def locations(value, path=()):
    yield path
    for key, child in (value.items() if isinstance(value, dict) else enumerate(value) if isinstance(value, list) else ()):
        yield from locations(child, path + (key,))


def replaced(value, path, replacement):
    if not path:
        return replacement
    copy = dict(value) if isinstance(value, dict) else list(value)
    copy[path[0]] = replaced(value[path[0]], path[1:], replacement)
    return copy


def holdings_or_value_error(provider, raw):
    try:
        fund = exposures.parse(provider, raw)
    except ValueError:
        return
    assert fund['rows'] and date.fromisoformat(fund['as_of'])


@pytest.mark.parametrize('payload', VANGUARD)
def test_the_invented_vanguard_layouts_parse(payload):
    assert exposures.parse('vanguard', json.dumps(payload).encode())['rows'][0]['ticker'] == 'A'


@settings(max_examples=400, deadline=None)
@given(st.data())
def test_any_reshaped_vanguard_payload_is_holdings_or_a_value_error(data):
    payload = data.draw(st.sampled_from(VANGUARD))
    path = data.draw(st.sampled_from(list(locations(payload))))
    holdings_or_value_error('vanguard', json.dumps(replaced(payload, path, data.draw(json_values))).encode())


@settings(max_examples=200, deadline=None)
@given(json_values)
def test_any_json_document_is_holdings_or_a_value_error(document):
    holdings_or_value_error('vanguard', json.dumps(document).encode())


@settings(max_examples=400, deadline=None)
@given(st.data())
def test_any_edited_holdings_table_is_holdings_or_a_value_error(data):
    provider = data.draw(st.sampled_from(sorted(TABLES)))
    text = TABLES[provider]
    start = data.draw(st.integers(0, len(text)))
    end = data.draw(st.integers(start, min(len(text), start + 12)))
    edit = data.draw(st.text(alphabet=st.sampled_from(',"\n\r\xa0﻿-0aé'), max_size=6))
    holdings_or_value_error(provider, (text[:start] + edit + text[end:]).encode())


@settings(max_examples=200, deadline=None)
@given(st.sampled_from(['vanguard', 'ishares', 'schwab']), st.binary(max_size=64))
def test_any_bytes_are_holdings_or_a_value_error(provider, raw):
    holdings_or_value_error(provider, raw)


@pytest.mark.parametrize('malformed', [b'[]', b'null', b'{"latestEffectiveDate": "2026-10-01", "2026-10-01": {"equity": [null]}}'])
def test_a_malformed_response_leaves_a_failure_receipt_and_the_next_fund_refreshes(tmp_path, malformed):
    good = json.dumps(VANGUARD[0]).encode()
    responses = {SOURCES['OTHER']['url']: malformed, SOURCES['VT']['url']: good}
    assert exposures.refresh(tmp_path, SOURCES, TODAY, responses.__getitem__) == {'OTHER': False, 'VT': True}
    failure = json.loads((tmp_path/'OTHER.error.json').read_text())
    assert failure['attempted_on'] == '2026-10-05' and 'Malformed composition payload' in failure['error']
    assert json.loads((tmp_path/'VT.json').read_text())['as_of'] == '2026-10-01'
    funds, receipts = exposures.load_funds(tmp_path, SOURCES, dict(max_checked_age_days=7,
                                           max_holdings_age_days={'vanguard': 60}), TODAY)
    assert set(funds) == {'VT'}
    assert [entry['refresh_due'] for entry in receipts] == [False, False]


def test_a_malformed_cached_file_is_an_unavailable_fund_not_a_crash(tmp_path):
    exposures.refresh(tmp_path, SOURCES, TODAY, lambda url: json.dumps(VANGUARD[0]).encode())
    receipt = json.loads((tmp_path/'VT.json').read_text())
    receipt['sha256'] = hashlib.sha256(b'[]').hexdigest()
    receipt['file'] = receipt['sha256'] + '.raw'
    (tmp_path/receipt['file']).write_bytes(b'[]')
    (tmp_path/'VT.json').write_text(json.dumps(receipt))
    funds, receipts = exposures.load_funds(tmp_path, SOURCES, dict(max_checked_age_days=7,
                                           max_holdings_age_days={'vanguard': 60}), TODAY)
    assert set(funds) == {'OTHER'}
    assert 'Malformed composition payload' in receipts[1]['warnings'][0]
