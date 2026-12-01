#!/usr/bin/env python3
"""Normalize an IBKR detailed activity statement without losing its evidence.

Writes derived Flex-shaped CSVs and a hashed .activity.json companion. Original
reports remain immutable under config/statements/. Orders and executions are
duplicate views; only Trade executions parent closed lots. WashSale rows have
explicit broker ST/LT character. Summary-only gains remain separate evidence.
The prior positions report supplies adjusted holding dates only after exact
lot identity checks; this importer deliberately refuses changed lot inventories.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
import csv
from datetime import date, datetime
from decimal import Decimal
import hashlib
import io
import json
from pathlib import Path

D = Decimal
ZERO = D(0)
TOL = D('.0001')
POSITION_HEADER = ['Symbol', 'Quantity', 'MarkPrice', 'PositionValue',
                   'CostBasisMoney', 'FifoPnlUnrealized', 'OpenDateTime',
                   'AssetClass', 'HoldingPeriodDateTime']
TRADE_HEADER = ['Symbol', 'TradeID', 'TradeDate', 'Quantity', 'TradePrice',
                'Proceeds', 'IBCommission', 'IBCommissionCurrency',
                'Open/CloseIndicator', 'CostBasis', 'FifoPnlRealized', 'OpenDateTime']
META = ['CurrencyPrimary', 'BaseCurrency', 'ReportDate', 'ActivitySchemaVersion']


def number(value: str) -> Decimal:
    result = D(value.replace(',', '') or '0')
    if not result.is_finite():
        raise ValueError('Non-finite statement amount')
    return result


def stamp(value: str) -> str:
    return date.fromisoformat(value[:10]).strftime('%Y%m%d')


def character(code: str) -> str:
    chars = set(code.split(';')) & {'ST', 'LT'}
    if len(chars) != 1:
        raise ValueError(f'Missing/ambiguous broker tax character: {code}')
    return chars.pop()


def csv_bytes(rows: list[list]) -> bytes:
    out = io.StringIO(newline='')
    csv.writer(out, lineterminator='\n').writerows(rows)
    return out.getvalue().encode()


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def previous_lots(path: Path) -> list[dict]:
    rows, header = [], []
    for cells in csv.reader(io.StringIO(path.read_text())):
        if cells and cells[0] in ('Symbol', 'CurrencyPrimary', 'Date/Time'):
            header = cells
            continue
        row = dict(zip(header, cells))
        if row.get('AssetClass') == 'STK' and number(row['Quantity']) > 0:
            rows.append(row)
    return rows


def normalize(source: Path, previous: Path) -> tuple[bytes, bytes, dict]:
    rows = list(csv.reader(io.StringIO(source.read_text(encoding='utf-8-sig'))))
    required_headers = {
        'Open Positions': ['DataDiscriminator', 'Asset Category', 'Currency', 'Symbol', 'Open', 'Quantity', 'Mult', 'Cost Price', 'Cost Basis', 'Close Price', 'Value', 'Unrealized P/L', 'Code'],
        'Trades': ['DataDiscriminator', 'Asset Category', 'Currency', 'Symbol', 'Date/Time', 'Exchange', 'Quantity', 'T. Price'],
        'Realized & Unrealized Performance Summary': ['Asset Category', 'Symbol', 'Cost Adj.', 'Realized S/T Profit', 'Realized S/T Loss', 'Realized L/T Profit', 'Realized L/T Loss', 'Realized Total'],
    }
    for section, prefix in required_headers.items():
        headers = [r[2:] for r in rows if r[:2] == [section, 'Header']]
        if not headers or any(h[:len(prefix)] != prefix for h in headers):
            raise ValueError(f'Missing/changed {section} header')
    info = {r[2]: r[3] for r in rows if r[:2] == ['Account Information', 'Data']}
    if info.get('Base Currency') != 'USD':
        raise ValueError('Statement must explicitly report USD base currency')
    periods = [r[3] for r in rows if r[:3] == ['Statement', 'Data', 'Period']]
    if len(periods) != 1:
        raise ValueError('Expected one statement period')
    start, end = [datetime.strptime(s.strip(), '%B %d, %Y').date()
                  for s in periods[0].split(' - ')]
    if start != date(end.year, 1, 1):
        raise ValueError('Expected January 1 through report date (YTD)')
    report_date = end.strftime('%Y%m%d')
    meta = ['USD', 'USD', report_date, '1']

    # Cash Report supplies actual and settled native balances. Only a single
    # non-base currency permits an unambiguous rate from the base-total bridge.
    cash = defaultdict(dict)
    for r in rows:
        if r[:2] == ['Cash Report', 'Data']:
            key = 'BASE_SUMMARY' if r[3] == 'Base Currency Summary' else r[3]
            if r[2] in cash[key]:
                raise ValueError('Duplicate cash report row')
            cash[key][r[2]] = number(r[4])
    if set(cash) != {'BASE_SUMMARY', 'USD', 'CAD'} or not cash['CAD'].get('Ending Cash'):
        raise ValueError('FX bridge requires exactly USD and nonzero CAD cash')
    fx = (cash['BASE_SUMMARY']['Ending Cash'] - cash['USD']['Ending Cash']) / cash['CAD']['Ending Cash']
    if not D('.5') < fx < D('1.1'):
        raise ValueError('Implausible implied CAD/USD cash-report rate')
    positions = [['CurrencyPrimary', 'EndingCash', 'EndingCashSecurities',
                  'EndingCashCommodities', 'BaseCurrency', 'ReportDate', 'SettledCash']]
    for currency in ('BASE_SUMMARY', 'CAD', 'USD'):
        c = cash[currency]
        positions.append([currency, c['Ending Cash'], '', '', 'USD', report_date,
                          c['Ending Settled Cash']])
    positions.append(POSITION_HEADER + META + ['BrokerTaxCharacter'])
    prior = previous_lots(previous)
    current = [r for r in rows if r[:3] == ['Open Positions', 'Data', 'Lot']]
    if len(prior) != len(current) or not current:
        raise ValueError('Changed lot inventory: reconcile holding dates and CAD basis before importing')
    for i, (old, r) in enumerate(zip(prior, current)):
        if r[3:5] != ['Stocks', 'USD']:
            raise ValueError('Unsupported non-USD-stock position')
        identity = (r[5], number(r[7]), number(r[10]), stamp(r[6]))
        old_identity = (old['Symbol'], number(old['Quantity']), number(old['CostBasisMoney']), old['OpenDateTime'][:8])
        if identity != old_identity:
            raise ValueError(f'Changed lot identity at row {i}: reconcile holding dates and CAD basis')
        hp = old.get('HoldingPeriodDateTime')
        if not hp:
            raise ValueError(f'Missing adjusted holding date at prior lot {i}')
        hp_date = datetime.strptime(hp[:8], '%Y%m%d').date()
        anniversary = date(hp_date.year + 1, hp_date.month, hp_date.day) if (hp_date.month, hp_date.day) != (2, 29) else date(hp_date.year + 1, 2, 28)
        if ('LT' if end > anniversary else 'ST') != character(r[14]):
            raise ValueError(f'Broker character conflicts with carried holding date at lot {i}')
        positions.append([r[5], r[7], r[11], r[12], r[10], r[13], old['OpenDateTime'], 'STK', hp] + meta + [character(r[14])])
    for summary_row in (r for r in rows if r[:3] == ['Open Positions', 'Data', 'Summary']):
        children = [r for r in current if r[5] == summary_row[5]]
        if not children or any(abs(sum((number(r[i]) for r in children), ZERO) - number(summary_row[i])) > D('.01') for i in (7, 10, 12)):
            raise ValueError('Open lot quantities/costs/values disagree with position summary')
    positions += [['Date/Time', 'FromCurrency', 'ToCurrency', 'Rate'], [report_date, 'CAD', 'USD', fx]]

    realized = [TRADE_HEADER + META + ['RecordType', 'TaxCharacter', 'SourceRow']]
    groups = []
    parent = None
    totals = defaultdict(lambda: [ZERO, ZERO])
    summary = {}
    forex = ZERO
    summary_total = None
    summary_asset = None
    for line, r in enumerate(rows, 1):
        if r[:2] == ['Realized & Unrealized Performance Summary', 'Data']:
            if r[2] == 'Total' and summary_asset == 'Stocks':
                summary_total = (number(r[5]) + number(r[6]), number(r[7]) + number(r[8]))
            elif r[2] not in ('Total', 'Total (All Assets)'):
                if r[2] not in ('Stocks', 'Forex'):
                    raise ValueError('Unsupported realized asset category')
                summary_asset = r[2]
            if r[2] == 'Stocks':
                st, lt = number(r[5]) + number(r[6]), number(r[7]) + number(r[8])
                if abs(st + lt - number(r[9])) > TOL:
                    raise ValueError(f'Summary components disagree at row {line}')
                if r[3].startswith('Total'):
                    summary_total = (st, lt)
                else:
                    if r[3] in summary:
                        raise ValueError('Duplicate summary symbol')
                    summary[r[3]] = (st, lt)
            elif r[2] == 'Forex' and not r[3].startswith('Total'):
                forex += number(r[9])
        if r[:2] != ['Trades', 'Data']:
            continue
        if r[3] == 'Forex':
            parent = None
            continue
        if r[3:5] != ['Stocks', 'USD']:
            raise ValueError('Unsupported trade asset/currency')
        kind, symbol = r[2], r[5]
        if kind == 'Order':
            parent = None
            continue  # duplicate of Trade execution rows
        if kind == 'Trade':
            codes = set(r[16].split(';'))
            oc = codes & {'O', 'C'}
            if len(oc) != 1 or not start <= date.fromisoformat(r[6][:10]) <= end:
                raise ValueError(f'Unsupported trade direction/date at row {line}')
            direction = oc.pop()
            parent = dict(line=line, symbol=symbol, date=stamp(r[6]), direction=direction,
                          quantity=abs(number(r[8])), pnl=number(r[14]), lots=[], wash=[])
            groups.append(parent)
            realized.append([symbol, f'statement-row-{line}', stamp(r[6]), number(r[8]), number(r[9]), number(r[11]), number(r[12]), 'USD', direction, number(r[13]), number(r[14]), ''] + meta + [kind, '', line])
        elif kind in ('ClosedLot', 'ClosedLot*', 'WashSale'):
            if parent is None or parent['symbol'] != symbol:
                raise ValueError(f'Orphan lot/adjustment at row {line}')
            char = character(r[16])
            pnl = number(r[14])
            totals[symbol][char == 'LT'] += pnl
            if kind == 'WashSale':
                parent['wash'].append(pnl)
                realized.append([symbol, '', parent['date'], number(r[8]), '', '', '', 'USD', '', '', number(r[14]), ''] + meta + [kind, char, line])
            else:
                if parent['direction'] != 'C':
                    raise ValueError('Closed lot belongs to a non-closing trade')
                parent['lots'].append((abs(number(r[8])), pnl))
                realized.append([symbol, '', parent['date'], number(r[8]), '', '', '', 'USD', 'C', number(r[13]), number(r[14]), stamp(r[6])] + meta + [kind, char, line])
        else:
            raise ValueError(f'Unsupported trade discriminator {kind}')
    if summary_total is None or not summary:
        raise ValueError('Missing stock realized summary')
    for i in (0, 1):
        if abs(sum((v[i] for v in summary.values()), ZERO) - summary_total[i]) > TOL:
            raise ValueError('Stock summary total disagrees with symbol rows')
    for g in groups:
        if g['direction'] == 'C' and abs(sum((q for q, _ in g['lots']), ZERO) - g['quantity']) > TOL:
            raise ValueError(f"Closed-lot quantities disagree at row {g['line']}")
        detail = sum((p for _, p in g['lots']), ZERO) + sum(g['wash'], ZERO)
        if abs(detail - g['pnl']) > TOL:
            raise ValueError(f"Lots plus explicit wash adjustments disagree at row {g['line']}")
    # Only accept summary differences for symbols wholly absent from trade
    # detail. A changed character/amount for a traded symbol is a hard failure.
    supplemental = []
    for symbol in summary.keys() | totals.keys():
        reported = summary.get(symbol, (ZERO, ZERO))
        detailed = totals.get(symbol, [ZERO, ZERO])
        if any(abs(reported[i] - detailed[i]) > TOL for i in (0, 1)):
            if symbol in {g['symbol'] for g in groups}:
                raise ValueError(f'Summary/detail tax character mismatch for {symbol}')
            supplemental.append(dict(symbol=symbol, short_term=str(reported[0]), long_term=str(reported[1])))

    realized.append(['Symbol', 'Date/Time', 'Amount', 'Description', 'Type'] + META + ['TaxCharacter'])
    dividends = ZERO
    for r in rows:
        if r[:2] == ['Dividends', 'Data'] and r[2] != 'Total':
            if r[2] != 'USD':
                raise ValueError('Unsupported dividend currency')
            dividends += number(r[5])
            if not start <= date.fromisoformat(r[3]) <= end:
                raise ValueError('Dividend date outside report period')
            symbol = r[4].split('(')[0].strip()
            # IBKR "Ordinary Dividend" does not establish US qualified status.
            char = 'ordinary' if '(Unqualified Dividend)' in r[4] else 'unknown'
            realized.append([symbol, stamp(r[3]), r[5], r[4], 'Dividends'] + meta + [char])
    if abs(dividends - cash['USD']['Dividends']) > D('.005'):
        raise ValueError('Dividend payments disagree with cash report')
    dates = [g['date'] for g in groups]
    closed = [g for g in groups if g['direction'] == 'C']
    audit = dict(schema_version=1, report_date=end.isoformat(), period_start=start.isoformat(),
                 base_currency='USD', sale_count=len(closed),
                 closed_lot_count=sum(len(g['lots']) for g in groups),
                 first_trade=datetime.strptime(min(dates), '%Y%m%d').date().isoformat() if dates else None,
                 last_trade=datetime.strptime(max(dates), '%Y%m%d').date().isoformat() if dates else None,
                 lot_pnl=str(sum((p for g in groups for _, p in g['lots']), ZERO)),
                 wash_adjustments=str(sum((p for g in groups for p in g['wash']), ZERO)),
                 trade_pnl=str(sum((g['pnl'] for g in groups), ZERO)),
                 detail_short_term=str(sum((v[0] for v in totals.values()), ZERO)),
                 detail_long_term=str(sum((v[1] for v in totals.values()), ZERO)),
                 reported_short_term=str(summary_total[0]), reported_long_term=str(summary_total[1]),
                 summary_only=sorted(supplemental, key=lambda r: r['symbol']),
                 forex_pnl=str(forex), dividend_cash=str(dividends),
                 cash_report={c: {k: str(v) for k, v in values.items()} for c, values in cash.items()},
                 cad_usd=str(fx), fx_provenance='Derived from (USD-equivalent ending cash minus native USD cash) / native CAD cash; exactly two currencies. Not a transaction-date tax FX rate.')
    return csv_bytes(positions), csv_bytes(realized), audit


def write_bundle(source: Path, previous: Path, output: Path) -> Path:
    pos, rea, audit = normalize(source, previous)
    day = audit['report_date']
    output.mkdir(parents=True, exist_ok=True)
    import os
    files = {'statement': source, 'holding_dates': previous,
             'positions': output / f'{day}.positions.csv',
             'realized': output / f'{day}.realized_ytd.csv'}
    files['positions'].write_bytes(pos)
    files['realized'].write_bytes(rea)
    audit['files'] = {key: dict(path=os.path.relpath(p, output), sha256=sha(p)) for key, p in files.items()}
    manifest = output / f'{day}.activity.json'
    manifest.write_text(json.dumps(audit, indent=2) + '\n')
    return manifest


def verify_bundle(path: Path) -> dict:
    audit = json.loads(path.read_text())
    if audit['schema_version'] != 1:
        raise ValueError('Unsupported activity schema')
    files = {k: path.parent / v['path'] for k, v in audit['files'].items()}
    for k, p in files.items():
        if sha(p) != audit['files'][k]['sha256']:
            raise ValueError(f'Activity evidence hash mismatch: {k}')
    pos, rea, expected = normalize(files['statement'], files['holding_dates'])
    if files['positions'].read_bytes() != pos or files['realized'].read_bytes() != rea:
        raise ValueError('Derived CSV differs from statement normalization')
    if expected != {k: v for k, v in audit.items() if k != 'files'}:
        raise ValueError('Activity audit differs from source evidence')
    return audit


def rebase_basis(document: dict, previous: Path, positions: Path) -> dict:
    """Preserve absolute CAD cost and stress bounds when only marks change."""
    import copy
    result = copy.deepcopy(document)
    if document['lots_sha256'] != sha(previous):
        raise ValueError('Basis does not match previous positions')
    for old, new, entry in zip(previous_lots(previous), previous_lots(positions), result['lots'], strict=True):
        if (old['Symbol'] != new['Symbol'] or new['Symbol'] != entry['symbol']
                or number(old['Quantity']) != number(new['Quantity'])
                or number(old['CostBasisMoney']) != number(new['CostBasisMoney'])):
            raise ValueError('Basis rebase requires unchanged lots')
        for key in ('value', 'low', 'high'):
            cost = number(str(entry['cad_per_usd'][key])) * number(old['PositionValue'])
            entry['cad_per_usd'][key] = float(cost / number(new['PositionValue']))
    result['lots_sha256'] = sha(positions)
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('statement', type=Path)
    parser.add_argument('--previous-positions', required=True, type=Path)
    parser.add_argument('--output-dir', required=True, type=Path)
    args = parser.parse_args()
    print(write_bundle(args.statement, args.previous_positions, args.output_dir))
