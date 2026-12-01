"""Read selected columns from a monthly household spreadsheet export."""
import csv
from datetime import datetime
from decimal import Decimal
import hashlib
import io

from . import last_closed, month, month_key, number


def parse_sheet(raw, snapshot):
    spec = snapshot['cash_sheet']
    rows = csv.reader(io.StringIO(raw.decode('utf-8-sig')))
    header = next(([v.strip() for v in row] for row in rows if spec['date'] in [v.strip() for v in row]), None)
    if not header:
        raise ValueError('The cash-flow sheet has no dated column header.')
    names = [spec['date'], spec['outflow'], *spec['spending_parts'], *spec['income_columns']]
    if any(header.count(name) != 1 for name in names) or len(set(names)) != len(names):
        raise ValueError('Reconcile the named cash-flow columns before importing.')
    indices = {name:header.index(name) for name in names}
    end = last_closed(snapshot['as_of'])
    spending_lag = spec.get('spending_recorded_months_later', 0)
    if spending_lag not in (0, 1):
        raise ValueError('Spending rows must label the spending month or the following month.')
    last_row = min(month(end, spending_lag), snapshot['as_of'])
    months = {}
    def money(text):
        text = text.strip().replace('$','').replace(',','').strip()
        if not text:
            return None
        if text == '-':
            return Decimal(0)
        if text.startswith('(') and text.endswith(')'):
            text = '-' + text[1:-1]
        return number(text, signed=True)

    for row in rows:
        if not any(v.strip() for v in row):
            continue
        day = datetime.strptime(row[indices[spec['date']]], '%m/%d/%Y').date()
        if day.day != 1:
            raise ValueError('Expected month-start dates in the cash-flow sheet.')
        if not month(end,-11) <= day <= last_row:
            continue
        if day in months or max(indices.values()) >= len(row):
            raise ValueError(f'Duplicate or truncated cash-flow row for {month_key(day)}.')
        amounts = {name:money(row[indices[name]]) for name in names[1:]}
        parts = [amounts[name] for name in spec['spending_parts']]
        total = amounts[spec['outflow']]
        if total is not None and all(v is not None for v in parts):
            if abs(sum(parts)-total) > Decimal('.02'):
                raise ValueError(f'The spending columns do not reconcile to outflow for {month_key(day)}.')
        else:
            amounts[spec['outflow']] = None
        months[day] = amounts
    windows = {}
    detail = {}
    for label,count in [('YTD', end.month if end.year==snapshot['as_of'].year else 0),('TTM',12)]:
        dates = [month(end,-i) for i in range(count)]
        if not dates:
            continue
        spending_rows = [month(d, spending_lag) for d in dates]
        totals = {}
        for name in names[1:]:
            source_rows = dates if name in spec['income_columns'] else spending_rows
            values = [months.get(d, {}).get(name) for d in source_rows]
            if all(v is not None for v in values):
                totals[name] = sum(values)
        if spec['outflow'] in totals:
            windows[label] = dict(spending=str(totals[spec['outflow']]),spending_currency=spec['currency'])
            detail[label] = {k:str(v) for k,v in totals.items()}
    if not windows:
        raise ValueError('The sheet lacks a complete spending window through ' + month_key(end) + '.')
    return windows, dict(closed=month_key(end),sha256=hashlib.sha256(raw).hexdigest(),
                         title=spec['title'],currency=spec['currency'],totals=detail,
                         spending_recorded_months_later=spending_lag)
