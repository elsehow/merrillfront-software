"""Read issuer-reported monthly NAV returns from iShares' SpreadsheetML export.

This adapter transports published percentages into the existing monthly source
normalizer. It does not calculate investment performance, fill missing months,
infer distributions, or modify the downloaded workbook.
"""
from datetime import datetime
import re
import xml.etree.ElementTree as ET

from .fund_history_sources import issuer_reinvested_months


NS = '{urn:schemas-microsoft-com:office:spreadsheet}'


def reported_months(content, *, fund_name, start, end):
    if not isinstance(content, bytes) or not fund_name:
        raise ValueError('Require original workbook bytes and an expected fund name')
    text = content.decode('utf-8')
    if '<!DOCTYPE' in text or '<!ENTITY' in text:
        raise ValueError('Workbook entity declarations are unsupported')
    # The source has malformed ampersands in its unrelated disclaimer sheet.
    # Read the one explicitly named Performance worksheet without repairing
    # data or claiming the entire workbook is well-formed. Exact extraction
    # boundaries are part of this publisher-specific format contract.
    sheets = re.findall(r'<ss:Worksheet ss:Name="Performance">.*?</ss:Worksheet>', text, re.S)
    if len(sheets) != 1:
        raise ValueError('Unexpected monthly NAV performance layout')
    rows = []
    try:
        workbook = ET.fromstring('<ss:Workbook xmlns:ss="'+NS[1:-1]+'">'+sheets[0]+'</ss:Workbook>')
        for node in workbook.findall(NS+'Worksheet/'+NS+'Table/'+NS+'Row'):
            cells = []
            for column, cell in enumerate(node.findall(NS + 'Cell'), 1):
                if (cell.get(NS + 'Formula') is not None
                        or cell.get(NS + 'MergeAcross') is not None
                        or cell.get(NS + 'Index', str(column)) != str(column)):
                    raise ValueError('Require explicit contiguous issuer data cells')
                data = cell.find(NS + 'Data')
                if data is None or list(data):
                    raise ValueError('Require scalar issuer data cells')
                cells.append((data.get(NS + 'Type'), data.text))
            rows.append(cells)
    except ET.ParseError as error:
        raise ValueError('Invalid issuer SpreadsheetML') from error
    if (len(rows) < 6
            or rows[0] != [('String', fund_name)] or rows[1] or rows[3]
            or len(rows[2]) != 2 or rows[2][0] != ('String', 'Fund Inception')
            or rows[2][1][0] != 'String'
            or rows[4] != [('String', 'Month End Date'), ('String', 'Monthly Total (NAV) Return')]):
        raise ValueError('Unexpected fund identity or monthly NAV performance layout')
    inception = datetime.strptime(rows[2][1][1], '%m/%d/%Y').date()
    monthly, missing, prior = {}, [], None
    for row in rows[5:]:
        if len(row) != 2 or row[0][0] != 'String':
            raise ValueError('Require date and monthly percent return')
        day = datetime.strptime(row[0][1], '%b %d, %Y').date()
        if day < inception or (prior is not None and day <= prior):
            raise ValueError('Issuer dates precede inception or are not strictly increasing')
        prior = day
        if row[1] == ('String', '--'):
            missing.append(day.isoformat())
            continue  # Requested missing months still fail in the shared reader.
        if row[1][0] != 'Number':
            raise ValueError('Require a numeric monthly percent return')
        monthly[day.isoformat()] = dict(annualizedReturns={'1MTH': float(row[1][1])})
    result = issuer_reinvested_months(dict(isDataAvailable=True, monthly=monthly), start=start, end=end)
    result['audit'].update(issuer='iShares', fund_name=fund_name,
        source_field='Performance!Month End Date / Monthly Total (NAV) Return',
        fund_inception=inception.isoformat(), missing_published_dates=missing,
        source_worksheet='Performance', full_workbook_xml_validated=False)
    return result
