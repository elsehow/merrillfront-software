"""Every layout a provider has published, through every consumer of its files.

Layout fixes used to land in one consumer: 0a7a844 taught only the evidence
bridge about regional column names and repeated byte-order marks, and the
composition import kept rejecting both. A layout added to a list below is run
through all of them. Invented holdings only.
"""
import csv
import hashlib
import io
from xml.sax.saxutils import escape

import pytest

from tools.facts import exposures, ishares_evidence, schf_issuer_review

ISHARES_HEADER = ['Ticker', 'Name', 'Asset Class', 'Location', 'Exchange', 'Currency',
                  'Market Value', 'Notional Value', 'Quantity', 'Price', 'FX Rate', 'Weight (%)']
ISHARES_ROWS = [
    ['CEDAR', 'Invented Cedar', 'Equity', 'United States', 'Invented Exchange', 'USD', '60', '60', '6', '10', '1', '60'],
    ['USD', 'Invented Cash', 'Cash', 'United States', 'Invented Exchange', 'USD', '40', '40', '40', '1', '1', '40'],
]
SCHWAB = ('As-Of-Date,Symbol,Percent of Assets,Name,Country,Sector\n'
          '2026-10-26,CEDAR,60,Invented Cedar,US,Technology\n2026-10-26,USD,40,Invented Cash,US,Cash\n')


def ishares_csv(date='Oct 26, 2026', header=ISHARES_HEADER, tail=''):
    out = io.StringIO()
    csv.writer(out).writerows([['iShares Invented Fund'], ['Fund Holdings as of', date], [], header, *ISHARES_ROWS])
    return (out.getvalue() + tail).encode()


def ishares_workbook(date='Oct 26, 2026', header=ISHARES_HEADER):
    table = [['iShares Invented Fund'], ['Fund Holdings as of', date], [], header, *ISHARES_ROWS]
    body = ''.join('<ss:Row>' + ''.join(f'<ss:Cell><ss:Data ss:Type="String">{escape(value)}</ss:Data></ss:Cell>'
                                        for value in row) + '</ss:Row>' for row in table)
    return ('<?xml version="1.0"?><ss:Workbook xmlns:ss="urn:schemas-microsoft-com:office:spreadsheet">'
            '<ss:Worksheet ss:Name="Disclaimers"><ss:Table><ss:Row><ss:Cell ss:HRef="https://example.invalid/?a=1&b=2" />'
            '</ss:Row></ss:Table></ss:Worksheet><ss:Worksheet ss:Name="Holdings"><ss:Table>' + body +
            '</ss:Table></ss:Worksheet></ss:Workbook>').encode()


REGIONAL = ['Issuer Ticker', *ISHARES_HEADER[1:8], 'Nominal', *ISHARES_HEADER[9:]]
BOM = '﻿'.encode()
ISHARES_LAYOUTS = {
    'csv': ishares_csv(),
    'workbook': ishares_workbook(),
    'day-first date': ishares_csv(date='26-Oct-2026'),
    'workbook with day-first date': ishares_workbook(date='26-Oct-2026'),
    'byte-order mark': BOM + ishares_csv(),
    'repeated byte-order mark': BOM + BOM + ishares_csv(),
    'workbook with repeated byte-order mark': BOM + BOM + ishares_workbook(),
    'regional column names': ishares_csv(header=REGIONAL),
    'workbook with regional column names': ishares_workbook(header=REGIONAL),
    'trailing non-breaking space row': ishares_csv(tail='\xa0\n'),
    'disclaimer footer': ishares_csv(tail='\n"Invented legal notice, with a comma."\n'),
    'non-breaking space row then footer': ishares_csv(tail='\xa0\n"Invented legal notice."\n'),
}
SCHWAB_LAYOUTS = {
    'csv': SCHWAB.encode(),
    'byte-order mark': BOM + SCHWAB.encode(),
    'repeated byte-order mark': BOM + BOM + SCHWAB.encode(),
    'disclaimer footer': (SCHWAB + '\n"Invented legal notice, with a comma."\n').encode(),
    'non-breaking space row then footer': (SCHWAB + '\xa0\n"Invented legal notice."\n').encode(),
    'trailing non-breaking space row': (SCHWAB + '\xa0\n').encode(),
}


@pytest.mark.parametrize('layout', ISHARES_LAYOUTS)
def test_every_ishares_layout_reads_the_same_through_every_consumer(layout):
    raw = ISHARES_LAYOUTS[layout]
    fund = exposures.parse('ishares', raw)
    assert (fund['as_of'], [row['ticker'] for row in fund['rows']], fund['published_weight']) == ('2026-10-26', ['CEDAR'], .6)
    observed = ishares_evidence.read(raw)
    assert (observed['as_of'], observed['fund_name']) == ('2026-10-26', 'iShares Invented Fund')
    assert [row['fields']['Ticker'] for row in observed['rows']] == ['CEDAR', 'USD']
    assert [row['fields']['Quantity'] for row in observed['rows']] == ['6', '40']
    assert observed['source_sha256'] == hashlib.sha256(raw).hexdigest()


@pytest.mark.parametrize('layout', SCHWAB_LAYOUTS)
def test_every_schwab_layout_reads_the_same_through_every_consumer(layout):
    raw = SCHWAB_LAYOUTS[layout]
    fund = exposures.parse('schwab', raw)
    assert (fund['as_of'], [row['ticker'] for row in fund['rows']], fund['published_weight']) == ('2026-10-26', ['CEDAR'], .6)
    identifiers = {'row': dict(raw_sha256=hashlib.sha256(raw).hexdigest())}
    assert [row['Symbol'] for row in schf_issuer_review.nonstock_rows(raw, identifiers, '2026-10-26')] == ['USD']


@pytest.mark.parametrize('tail', ['LATE,Late row,Equity,United States,Invented Exchange,USD,1,1,1,1,1,1\n', 'stray\n'])
def test_ishares_rows_after_the_table_ended_are_still_refused(tail):
    with pytest.raises(ValueError):
        exposures.parse('ishares', ishares_csv(tail='\n' + tail if tail.startswith('LATE') else tail))


def test_schwab_holdings_after_a_footer_are_still_refused():
    with pytest.raises(ValueError, match='footer boundary'):
        exposures.parse('schwab', (SCHWAB + '\n"Invented legal notice."\n2026-10-26,LATE,1,Late row,US,Technology\n').encode())
