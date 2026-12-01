"""Invented browser-download formats; no copied provider holdings."""
from copy import deepcopy
from datetime import date, timedelta
from decimal import Decimal
import csv
import hashlib
import io
from xml.sax.saxutils import escape

import pytest

from tools.facts.compositions import Store, composition_book
from tools.facts.exposures import parse

TODAY = date(2026, 10, 28)
HEADER = ['Ticker', 'Name', 'Asset Class', 'Weight (%)', 'Location', 'CUSIP', 'SEDOL']
ROWS = [
    ['A', 'Invented A', 'Equity', '60.12345', 'United States', '123456101', ''],
    ['B', 'Invented B', 'Equity', '30.00001', 'Japan', '', ''],
    ['Z', 'Invented rounded zero', 'Equity', '0', 'Japan', '', ''],
    ['U', 'Invented missing weight', 'Equity', '', 'Japan', '', ''],
    ['USD', 'Invented cash', 'Cash', '9.87654', 'United States', '', ''],
    ['FUT', 'Invented future', 'Futures', '0', '--', '', ''],
]


def csv_bytes(rows):
    out = io.StringIO()
    csv.writer(out).writerows(rows)
    return out.getvalue().encode()


def workbook(rows=None, header=None):
    rows = deepcopy(ROWS if rows is None else rows)
    table = [['Fund Holdings as of', 'Oct 26, 2026'], [], header or HEADER, *rows]
    def cell(value):
        if isinstance(value, tuple):
            kind, value = value
        else:
            kind = 'String'
        return f'<ss:Cell><ss:Data ss:Type="{kind}">{escape(value)}</ss:Data></ss:Cell>'
    body = ''.join('<ss:Row>' + ''.join(map(cell, row)) + '</ss:Row>' for row in table)
    return ('<?xml version="1.0"?><ss:Workbook xmlns:ss="urn:schemas-microsoft-com:office:spreadsheet">'
            '<ss:Worksheet ss:Name="Disclaimers"><ss:Table><ss:Row>'
            '<ss:Cell ss:HRef="https://example.invalid/?a=1&b=2" />'
            '</ss:Row></ss:Table></ss:Worksheet>'
            '<ss:Worksheet ss:Name="Holdings"><ss:Table>' + body + '</ss:Table></ss:Worksheet>'
            '<ss:Worksheet ss:Name="Historical"><ss:Table><ss:Row>'
            '<ss:Cell><ss:Data ss:Type="String">Unrelated invented history</ss:Data></ss:Cell>'
            '</ss:Row></ss:Table></ss:Worksheet></ss:Workbook>').encode()


def source(provider, **extra):
    return dict(provider=provider, page='https://example.invalid/fund',
                url='https://example.invalid/holdings', min_published_weight=.9,
                max_turnover=.25, **extra)


def store(tmp_path, **sources):
    return Store(tmp_path, dict(schema_version=1, sources=sources,
        policy=dict(max_checked_age_days=7, retry_after_days=1,
                    max_holdings_age_days={'ishares': 7, 'schwab': 7})))


def test_xml_matches_csv_and_preserves_precision_unknowns_and_categories():
    rows = deepcopy(ROWS)
    rows[0][3] = ('Number', '60.12345')
    xml = parse('ishares', workbook(rows))
    csv = parse('ishares', csv_bytes([['Fund Holdings as of', 'Oct 26, 2026'], HEADER, *ROWS]))
    assert xml == csv
    assert xml['as_of'] == '2026-10-26'
    assert xml['coverage']['published_equity_weight'] == '0.9012346'
    assert xml['coverage']['unweighted_equity_rows'] == 1
    assert xml['coverage']['zero_weight_equity_rows'] == 1
    assert xml['coverage']['reported_categories']['provider:Futures'] == dict(
        reported_weight='0', rows=1, unweighted_rows=0)
    assert xml['rows'][1]['cusip'] == ''


def test_optional_type_column_and_sparse_optional_cell_do_not_shift_fields():
    rows = [r[:2] + ['STOCK'] + r[2:] for r in ROWS]
    raw = workbook(rows, HEADER[:2] + ['Type'] + HEADER[2:])
    assert parse('ishares', raw) == parse('ishares', workbook())
    # Omit optional Type in the first row; explicit column 4 keeps Equity aligned.
    raw = raw.replace(b'<ss:Cell><ss:Data ss:Type="String">STOCK</ss:Data></ss:Cell>', b'', 1)
    raw = raw.replace(b'<ss:Cell><ss:Data ss:Type="String">Equity',
                      b'<ss:Cell ss:Index="4"><ss:Data ss:Type="String">Equity', 1)
    assert parse('ishares', raw) == parse('ishares', workbook())


@pytest.mark.parametrize('change', [
    lambda b: b.replace(b'ss:Name="Holdings"', b'ss:Name="Other"'),
    lambda b: b.replace(b'ss:Name="Historical"', b'ss:Name="Holdings"'),
    lambda b: b.replace(b'Invented A', b'Invented A & bad XML'),
    lambda b: b.replace(b'<ss:Workbook', b'<!DOCTYPE x [<!ENTITY x "bad">]><ss:Workbook', 1),
    lambda b: b.replace(b'<ss:Cell>', b'<ss:Cell ss:Formula="=1+1">'),
    lambda b: b.replace(b'<ss:Cell>', b'<ss:Cell ss:Index="1000000000">'),
    lambda b: b.replace(b'ss:Type="String"', b'ss:Type="Error"'),
])
def test_unsupported_or_malformed_xml_never_falls_back_to_other_sheets(change):
    with pytest.raises(ValueError):
        parse('ishares', change(workbook()))


@pytest.mark.parametrize('row', [ROWS[0][:-1], [*ROWS[0], 'extra'],
    ['A', 'Invented A', '', '100', 'US', '', '']])
def test_incomplete_or_unclassified_ishares_rows_fail(row):
    with pytest.raises(ValueError):
        parse('ishares', workbook([row]))


def test_numeric_identifiers_are_not_silently_coerced():
    rows = deepcopy(ROWS)
    rows[0][5] = ('Number', '123456101')
    with pytest.raises(ValueError, match='metadata'):
        parse('ishares', workbook(rows))


def test_distinct_missing_tickers_remain_unresolved_without_losing_weight(tmp_path):
    rows = [
        ['--', 'Invented unlisted A', 'Equity', '60', 'India', '', ''],
        ['--', 'Invented unlisted B', 'Equity', '40', 'India', '', ''],
    ]
    cache = store(tmp_path, TEST=source('ishares'))
    cache.ingest('TEST', workbook(rows), TODAY)
    bundle = cache.freeze(['TEST'], TODAY)
    fund = bundle['snapshots']['TEST']['fund']
    assert len(fund['rows']) == 2
    assert all(r['ticker'] == '' for r in fund['rows'])
    assert Decimal(fund['coverage']['published_equity_weight']) == 1
    book, estimates = composition_book(bundle, identity_basis='provider_and_estimated_v1')
    assert book['funds']['TEST'] == {}
    assert estimates == []
    rows[1][1] = rows[0][1]
    with pytest.raises(ValueError, match='Duplicate'):
        cache.ingest('TEST', workbook(rows), TODAY)


def test_xml_store_freezes_and_failed_update_preserves_original_bytes(tmp_path):
    cache = store(tmp_path, TEST=source('ishares'))
    original = workbook()
    cache.ingest('TEST', original, TODAY)
    bundle = cache.freeze(['TEST'], TODAY)
    book, estimates = composition_book(bundle, identity_basis='provider_and_estimated_v1')
    assert book['funds']['TEST'] == {'cusip-issuer:123456': '0.6012345'}
    assert estimates == []
    bad = original.replace(b'Invented A', b'Invalid & name')
    with pytest.raises(ValueError):
        cache.ingest('TEST', bad, TODAY)
    state = cache.status(TODAY)['TEST']
    assert state['accepted'] == bundle['snapshots']['TEST']['content_sha256']
    assert not state['ready']
    assert state['last_attempt']['raw_sha256'] == hashlib.sha256(bad).hexdigest()
    assert (tmp_path / 'raw' / (hashlib.sha256(original).hexdigest() + '.raw')).read_bytes() == original
    with pytest.raises(ValueError, match='unavailable'):
        cache.freeze(['TEST'], TODAY)


def test_manual_file_provenance_never_implies_network_retrieval(tmp_path):
    manual = source('ishares', acquisition='manual_file')
    del manual['url']
    cache = store(tmp_path, MANUAL=manual, DOWNLOAD=source('ishares'))
    cache.ingest('MANUAL', workbook(), TODAY)
    bundle = cache.freeze(['MANUAL'], TODAY)
    assert bundle['snapshots']['MANUAL']['source'] == manual
    calls = []
    def fetch(url):
        calls.append(url)
        return workbook()
    assert cache.refresh_due(TODAY, fetch) == {'DOWNLOAD': 'updated'}
    assert calls == ['https://example.invalid/holdings']
    later = TODAY + timedelta(days=8)
    assert not cache.status(later)['MANUAL']['ready']
    assert cache.status(later)['MANUAL']['refresh_due']
    with pytest.raises(ValueError, match='unavailable'):
        cache.freeze(['MANUAL'], later)
    with pytest.raises(ValueError, match='verified download URL'):
        store(tmp_path, TEST=source('ishares', acquisition='manual_file'))
    with pytest.raises(ValueError, match='acquisition'):
        store(tmp_path, TEST=source('ishares', acquisition='guess'))


SCHWAB_HEADER = ['As-Of-Date', 'Symbol', 'Name', 'Percent of Assets', 'Country', 'Sector']
SCHWAB_ROWS = [
    ['2026-10-26', '000123', 'Invented A', '99.5000000001', 'JP', 'Technology'],
    ['2026-10-26', 'USD', 'Invented cash', '0.4999999999', 'US', 'Cash'],
    ['2026-10-26', 'FUT', 'Invented derivative', '0', 'US', ''],
]


def test_schwab_prose_footer_is_not_a_holding_or_date(tmp_path):
    raw = csv_bytes([SCHWAB_HEADER, *SCHWAB_ROWS, [], [],
                     ['Invented disclaimer, including a comma'], ['Another invented notice'], []])
    fund = parse('schwab', raw)
    assert fund['as_of'] == '2026-10-26'
    assert fund['rows'][0]['ticker'] == '000123'
    assert fund['coverage']['published_equity_weight'] == '0.995000000001'
    category = next(iter(fund['coverage']['reported_categories'].values()))
    assert category == dict(reported_weight='0.004999999999', rows=2, unweighted_rows=0)
    cache = store(tmp_path, TEST=source('schwab'))
    cache.ingest('TEST', raw, TODAY)
    assert cache.freeze(['TEST'], TODAY)['snapshots']['TEST']['fund'] == fund


@pytest.mark.parametrize('tail', [
    [['bad-date', 'B', 'Invented B', '0.1', 'US', 'Technology']],
    [['', 'B', 'Invented B', '0.1', 'US', 'Technology']],
    [['2026-10-25', 'B', 'Invented B', '0.1', 'US', 'Technology']],
    [['2026-10-26']],
    [['Unexpected prose without separator']],
    [[], ['Invented footer'], SCHWAB_ROWS[0]],
])
def test_schwab_footer_handling_does_not_hide_bad_holdings(tail):
    with pytest.raises(ValueError):
        parse('schwab', csv_bytes([SCHWAB_HEADER, *SCHWAB_ROWS, *tail]))


def test_schwab_official_bbg_figi_column_is_retained_and_conflicts_rejected():
    header = 'As-Of-Date,Symbol,Name,Percent of Assets,Country,Sector,BBG FIGI,FIGI\n'
    row = '2026-10-28,INV,Invented stock,100,US,Industrials,BBG000000001,'
    fund = parse('schwab', (header + row + '\n').encode())
    assert fund['rows'][0]['figi'] == 'BBG000000001'
    with pytest.raises(ValueError, match='Conflicting Schwab FIGI'):
        parse('schwab', (header + row + 'BBG000000002\n').encode())


@pytest.mark.parametrize('value', [-1, 'NaN', 'Infinity', 'not a number', 1000000000000001])
def test_vanguard_invalid_stock_market_values_are_not_admitted(value):
    import json
    raw = json.dumps({'latestEffectiveDate':'2026-10-28','2026-10-28':{'equity':[
        dict(holdingName='Invented stock',percentOfFunds=100,marketValue=value)]}}).encode()
    with pytest.raises(ValueError,match='market value'):
        parse('vanguard',raw)
