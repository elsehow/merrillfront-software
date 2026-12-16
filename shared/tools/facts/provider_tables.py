"""The one reader of provider holdings downloads, for every consumer.

Each layout a provider has actually published is accepted here or nowhere:
byte-order marks, blank and footer rows, date formats and regional column
names. Callers pass the original bytes, so none of them can decode or trim
differently. test_provider_tables.py runs every listed layout through every
consumer.
"""
import csv
from datetime import date, datetime
from decimal import Decimal, InvalidOperation
import io
import re
import xml.etree.ElementTree as ET

from tools.facts import native_readers

ISHARES_DATE_FORMATS = ('%b %d, %Y', '%d-%b-%Y')
ISHARES_COLUMN_ALIASES = {'Nominal': 'Quantity'}


def decode(raw):
    return raw.decode('utf-8-sig').lstrip('\ufeff')


def blank(row):
    """An empty row, or one holding only whitespace such as a non-breaking space."""
    return all(isinstance(value, str) and value.strip() == '' for value in row)


def _spreadsheet_rows(text):
    """Read only the named Holdings sheet of an iShares SpreadsheetML export.

    Some exports have invalid unescaped links in the separate disclaimer sheet.
    Never repair XML, evaluate formulas, or substitute Historical holdings.
    Original bytes, including the unused sheets, remain in the source receipt.
    """
    namespace = 'urn:schemas-microsoft-com:office:spreadsheet'
    if len(text) > 32 * 1024 * 1024 or re.search(r'<!\s*(?:DOCTYPE|ENTITY)\b', text, re.I):
        raise ValueError('Unsupported iShares XML size or entity declaration')
    sheets = re.findall(
        r'<ss:Worksheet\b[^>]*\bss:Name=[\"\']Holdings[\"\'][^>]*>.*?</ss:Worksheet\s*>', text, re.S)
    if len(sheets) != 1:
        raise ValueError('Expected exactly one iShares Holdings worksheet')
    try:
        root = ET.fromstring(f'<ss:Workbook xmlns:ss="{namespace}">{sheets[0]}</ss:Workbook>')
    except ET.ParseError as error:
        raise ValueError('Malformed iShares Holdings worksheet') from error
    ns = {'ss': namespace}
    tables = root.findall('ss:Worksheet/ss:Table', ns)
    if len(tables) != 1:
        raise ValueError('Expected exactly one iShares holdings table')
    tag = '{' + namespace + '}'
    rows = []
    for row in tables[0].findall('ss:Row', ns):
        if len(rows) >= 50_000:
            raise ValueError('Too many iShares holdings rows')
        values = []
        for cell in row.findall('ss:Cell', ns):
            if tag + 'Formula' in cell.attrib:
                raise ValueError('Formulas are unsupported in iShares holdings')
            index = int(cell.get(tag + 'Index', len(values) + 1))
            merged = int(cell.get(tag + 'MergeAcross', 0))
            if not len(values) < index <= 64 or not 0 <= merged <= 64 - index:
                raise ValueError('Invalid iShares cell index or merge')
            values.extend([''] * (index - len(values) - 1))
            data = cell.findall('ss:Data', ns)
            if len(data) > 1:
                raise ValueError('Multiple values in an iShares cell')
            value = ''
            if data:
                value = ''.join(data[0].itertext()).strip()
                kind = data[0].get(tag + 'Type')
                if kind == 'Number':
                    try:
                        value = Decimal(value)
                    except InvalidOperation as error:
                        raise ValueError('Invalid iShares numeric cell') from error
                elif kind != 'String':
                    raise ValueError('Unsupported iShares cell type')
            values.append(value)
            values.extend([''] * merged)
        rows.append(values)
    return rows


def ishares_table(raw):
    """Rows of an iShares holdings download, CSV or SpreadsheetML, under canonical column names."""
    text = decode(raw)
    rows = (_spreadsheet_rows(text) if text.lstrip().startswith('<')
            else list(csv.reader(io.StringIO(text))))
    for row in rows:
        if row[:2] == ['Issuer Ticker', 'Name']:
            row[:] = ['Ticker', *(ISHARES_COLUMN_ALIASES.get(value, value) for value in row[1:])]
    return rows


def ishares_records(rows):
    headers = [i for i, row in enumerate(rows) if row[:2] == ['Ticker', 'Name']]
    if len(headers) != 1:
        raise ValueError('Expected exactly one iShares holdings header')
    start = headers[0]
    dates = [r[1] for r in rows[:start] if len(r) == 2 and r[0] == 'Fund Holdings as of']
    if len(dates) != 1 or not isinstance(dates[0], str):
        raise ValueError('Expected exactly one iShares source date')
    stamp = None
    for pattern in ISHARES_DATE_FORMATS:
        try:
            stamp = datetime.strptime(dates[0], pattern).date().isoformat()
            break
        except ValueError:
            continue
    if stamp is None:
        raise ValueError('Unrecognized iShares source date: ' + dates[0])
    header = rows[start]
    required = {'Ticker', 'Name', 'Asset Class', 'Weight (%)', 'Location'}
    if len(set(header)) != len(header) or not required.issubset(header):
        raise ValueError('Invalid iShares holdings columns')
    records = []
    ended = False
    for row in rows[start + 1:]:
        if blank(row):
            ended = True
            continue
        if ended:
            if sum(1 for v in row if not blank([v])) > 1:
                raise ValueError('iShares holdings rows continue after the table ended')
            continue
        if len(row) != len(header):
            raise ValueError('Incomplete iShares holdings row')
        record = dict(zip(header, row))
        if not isinstance(record['Asset Class'], str) or not record['Asset Class']:
            raise ValueError('Missing iShares asset class')
        records.append(record)
    return stamp, records


def _native_records(provider, raw):
    source = native_readers.read('reference', provider, '-', input_bytes=raw)
    if source is not None:
        _decimal_cells(source['records'])
    return source


def _decimal_cells(records):
    for record in records:
        for name, value in record.items():
            if isinstance(value, dict):
                record[name] = Decimal(value['decimal'])


def vanguard_source(raw):
    try:
        source = native_readers.read('reference', 'vanguard', '-', input_bytes=raw)
    except ValueError as error:
        raise ValueError(f'Malformed composition payload: {error}') from error
    if source is not None:
        _decimal_cells(source['equity'])
        for records in source['categories'].values():
            _decimal_cells(records)
    return source


def ishares_source(raw):
    native = _native_records('ishares', raw)
    if native is not None:
        return native['as_of'], native['records'], native['fund_name']
    table = ishares_table(raw)
    names = [row[0] for row in table[:8] if len(row) == 1 and
             isinstance(row[0], str) and row[0].startswith('iShares ')]
    stamp, records = ishares_records(table)
    return stamp, records, names[0] if len(names) == 1 else None


def schwab_records(raw):
    native = _native_records('schwab', raw)
    if native is not None:
        return native['as_of'], native['records']
    rows = iter(csv.reader(io.StringIO(decode(raw))))
    header = next(rows, [])
    required = {'As-Of-Date', 'Symbol', 'Name', 'Percent of Assets', 'Country', 'Sector'}
    if len(set(header)) != len(header) or not required.issubset(header):
        raise ValueError('Invalid Schwab holdings columns')
    records, dates = [], set()
    separated = footer = False
    for row in rows:
        if blank(row):
            separated = True
            continue
        # A single prose cell after a blank separator is a disclaimer. A date
        # or any populated holdings columns must still undergo strict validation.
        if (separated and len(row) == 1 and row[0]
                and not re.match(r'\d{4}-', row[0])):
            footer = True
            continue
        if footer or len(row) != len(header):
            raise ValueError('Malformed Schwab holdings row or footer boundary')
        record = dict(zip(header, row))
        dates.add(date.fromisoformat(record['As-Of-Date']).isoformat())
        records.append(record)
        separated = False
    if len(dates) != 1:
        raise ValueError('Schwab holdings must have exactly one source date')
    return dates.pop(), records
