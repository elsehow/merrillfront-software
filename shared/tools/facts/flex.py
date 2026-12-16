#!/usr/bin/env python3
"""One IBKR Activity Flex XML parser. Broker originals and derivatives are private.

`check REPORT.xml` validates without publishing. `verify MANIFEST` replays the
normalization; both applications use this implementation. See import_report.py
for atomic activation and preservation of the separate Canadian basis history.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from datetime import datetime, date
from decimal import Decimal as D
import json
from pathlib import Path
import sys
import xml.etree.ElementTree as ET

from activity import POSITION_HEADER, TRADE_HEADER, META, csv_bytes, sha

ZERO = D(0)
TOL = D('.0001')
VERSION = 2


def _native(*arguments):
    if __package__:
        from .native_readers import read
    elif Path(__file__).with_name('native_readers.py').is_file():
        from native_readers import read
    else:
        return None  # Older standalone installations bundle only this script.
    return read('flex', *arguments)


def need(row, field):
    value = row.get(field)
    if value is None or not value.strip():
        raise ValueError(f'{row.tag}: missing {field}')
    return value


def amount(row, field):
    value = D(need(row, field))
    if not value.is_finite():
        raise ValueError(f'{row.tag}: non-finite {field}')
    return value


def day(value):
    return datetime.strptime(value.split(';')[0], '%Y%m%d').date()


def tax_character(row):
    values = set(need(row, 'notes').split(';')) & {'ST', 'LT'}
    if len(values) != 1:
        raise ValueError('Lot/wash adjustment requires explicit broker ST/LT character')
    return values.pop()


def normalize(source: Path):
    native = _native('derive', source)
    if native is not None:
        return native['positions'].encode(), native['realized'].encode(), native['audit']
    raw = source.read_bytes()
    if b'<!DOCTYPE' in raw or b'<!ENTITY' in raw:
        raise ValueError('XML document types and entities are unsupported')
    root = ET.fromstring(raw)
    statements = root.findall('./FlexStatements/FlexStatement')
    if root.tag != 'FlexQueryResponse' or root.get('type') != 'AF' or len(statements) != 1:
        raise ValueError('Expected one account in one Activity Flex statement')
    statement = statements[0]
    account = need(statement, 'accountId')
    start, end = day(need(statement, 'fromDate')), day(need(statement, 'toDate'))
    if start != date(end.year, 1, 1) or end < start:
        raise ValueError('Expected January 1 through report end date (YTD)')
    required = ('AccountInformation', 'OpenPositions', 'CashReport', 'Trades',
                'CashTransactions', 'FIFOPerformanceSummaryInBase',
                'CorporateActions', 'Transfers', 'ConversionRates')
    for section in required:
        if len(statement.findall(section)) != 1:
            raise ValueError(f'Missing/duplicate {section} section')
    info = statement.find('AccountInformation')
    if need(info, 'currency') != 'USD' or need(info, 'accountId') != account:
        raise ValueError('Expected one explicitly USD-base account')
    for section in statement:
        for row in section:
            if row.tag != 'ConversionRate' and need(row, 'accountId') != account:
                raise ValueError('Mixed account identities in report')

    stamp = end.strftime('%Y%m%d')
    meta = ['USD', 'USD', stamp, str(VERSION)]
    cash = {}
    for r in statement.find('CashReport'):
        c = need(r, 'currency')
        if c in cash or day(need(r, 'fromDate')) != start or day(need(r, 'toDate')) != end:
            raise ValueError('Duplicate/misdated cash report')
        cash[c] = {name: amount(r, field) for name, field in {
            'Starting Cash': 'startingCash', 'Ending Cash': 'endingCash',
            'Ending Settled Cash': 'endingSettledCash', 'Dividends': 'dividends',
            'Broker Interest Paid and Received': 'brokerInterest',
            'Payment In Lieu': 'paymentInLieu', 'Withholding Tax': 'withholdingTax',
            'Deposits/Withdrawals': 'depositWithdrawals',
        }.items()}
    if not {'BASE_SUMMARY', 'USD'} <= cash.keys() or set(cash) - {'BASE_SUMMARY', 'USD', 'CAD'}:
        raise ValueError('Supported cash currencies are USD and CAD, with a base summary')
    rates = {}
    for r in statement.find('ConversionRates'):
        when = day(need(r, 'reportDate'))
        key = (when, need(r, 'fromCurrency'), need(r, 'toCurrency'))
        rate = amount(r, 'rate')
        if not start <= when <= end or rate <= 0 or key in rates:
            raise ValueError('Invalid/duplicate FX rate')
        rates[key] = rate
    fx = rates.get((end, 'CAD', 'USD'))
    if fx is None:
        raise ValueError('Report-end CAD/USD conversion rate is missing')
    native = cash['USD']['Ending Cash'] + cash.get('CAD', {}).get('Ending Cash', ZERO) * fx
    if abs(native - cash['BASE_SUMMARY']['Ending Cash']) > D('.01'):
        raise ValueError('Native cash does not reconcile to base cash at report FX')
    positions = [['CurrencyPrimary', 'EndingCash', 'EndingCashSecurities',
                  'EndingCashCommodities', 'BaseCurrency', 'ReportDate', 'SettledCash']]
    for c, values in sorted(cash.items()):
        positions.append([c, values['Ending Cash'], '', '', 'USD', stamp, values['Ending Settled Cash']])
    positions.append(POSITION_HEADER + META + ['OriginatingTransactionID', 'OriginatingOrderID'])
    open_lots = list(statement.find('OpenPositions'))
    if not open_lots:
        raise ValueError('Open-position lots are missing')
    for r in open_lots:
        if (r.tag != 'OpenPosition' or need(r, 'levelOfDetail') != 'LOT'
                or need(r, 'assetCategory') != 'STK' or need(r, 'currency') != 'USD'):
            raise ValueError('Expected USD stock/ETF positions at LOT detail')
        if day(need(r, 'reportDate')) != end:
            raise ValueError('Position report date differs from statement end')
        acquired, held = need(r, 'openDateTime'), need(r, 'holdingPeriodDateTime')
        if day(acquired) > end or day(held) > end:
            raise ValueError('Position acquisition/holding date after report end')
        qty, price, value, cost, pnl = [amount(r, f) for f in
            ('position', 'markPrice', 'positionValue', 'costBasisMoney', 'fifoPnlUnrealized')]
        if (qty <= 0 or price <= 0 or cost < 0 or abs(qty * price - value) > D('.01')
                or abs(value - cost - pnl) > D('.01')):
            raise ValueError('Invalid long-only position or quantity/value mismatch')
        positions.append([need(r, 'symbol'), qty, price, value, cost, pnl, acquired,
                          'STK', held] + meta + [r.get('originatingTransactionID', ''), r.get('originatingOrderID', '')])
    positions += [['Date/Time', 'FromCurrency', 'ToCurrency', 'Rate'], [stamp, 'CAD', 'USD', fx]]

    realized = [TRADE_HEADER + META + ['RecordType', 'TaxCharacter', 'SourceRow', 'HoldingPeriodDateTime']]
    groups, current, seen = [], None, set()
    totals = defaultdict(lambda: [ZERO, ZERO])
    for index, r in enumerate(statement.find('Trades')):
        if r.tag == 'Order':
            current = None  # An order is another view of the executions; never add both.
            continue
        if r.tag == 'Trade':
            current = None
            ident = need(r, 'tradeID')
            if ident in seen:
                raise ValueError('Duplicate execution tradeID')
            seen.add(ident)
            if not start <= day(need(r, 'tradeDate')) <= end:
                raise ValueError('Trade outside statement period')
            currency = need(r, 'currency')
            if need(r, 'assetCategory') == 'CASH':
                continue  # Native FX trades are retained in the XML, not stock gains.
            if r.get('assetCategory') != 'STK' or currency != 'USD':
                raise ValueError('Unsupported security asset/currency')
            direction = need(r, 'openCloseIndicator')
            if direction not in ('O', 'C'):
                raise ValueError('Unsupported trade direction')
            current = dict(symbol=need(r, 'symbol'), date=need(r, 'tradeDate'),
                           direction=direction, qty=abs(amount(r, 'quantity')),
                           pnl=amount(r, 'fifoPnlRealized'), lots=[], wash=[])
            groups.append(current)
            realized.append([current['symbol'], ident, current['date'], amount(r, 'quantity'),
                             amount(r, 'tradePrice'), amount(r, 'proceeds'), amount(r, 'ibCommission'),
                             need(r, 'ibCommissionCurrency'), direction, amount(r, 'cost'), current['pnl'], '']
                            + meta + ['Trade', '', index, ''])
        elif r.tag in ('Lot', 'WashSale'):
            if (current is None or need(r, 'symbol') != current['symbol']
                    or need(r, 'currency') != 'USD' or need(r, 'assetCategory') != 'STK'):
                raise ValueError('Orphan/mismatched closed lot or wash adjustment')
            acquired, held = need(r, 'openDateTime'), need(r, 'holdingPeriodDateTime')
            if day(acquired) > day(current['date']) or day(held) > day(current['date']):
                raise ValueError('Invalid closed-lot holding date')
            char, pnl = tax_character(r), amount(r, 'fifoPnlRealized')
            qty = amount(r, 'quantity')
            totals[current['symbol']][char == 'LT'] += pnl
            if r.tag == 'Lot':
                current['lots'].append((abs(qty), pnl))
            else:
                current['wash'].append(pnl)
            kind = 'ClosedLot' if r.tag == 'Lot' else 'WashSale'
            realized.append([current['symbol'], '', current['date'], qty, '', '', '', 'USD',
                             current['direction'], amount(r, 'cost') if r.tag == 'Lot' else ZERO, pnl, acquired]
                            + meta + [kind, char, index, held])
        else:
            raise ValueError(f'Unsupported Trades row: {r.tag}')
    for g in groups:
        if g['direction'] == 'C' and abs(sum((q for q, _ in g['lots']), ZERO) - g['qty']) > TOL:
            raise ValueError(f"Closed-lot quantities disagree: {g['symbol']}")
        if abs(sum((p for _, p in g['lots']), ZERO) + sum(g['wash'], ZERO) - g['pnl']) > TOL:
            raise ValueError(f"Execution and lot/wash P&L disagree: {g['symbol']}")

    actions = defaultdict(lambda: ZERO)
    action_count = 0
    for r in statement.find('CorporateActions'):
        if not start <= day(need(r, 'reportDate')) <= end or need(r, 'currency') != 'USD':
            raise ValueError('Unsupported corporate-action date/currency')
        actions[need(r, 'symbol')] += amount(r, 'fifoPnlRealized')
        action_count += 1
    for r in statement.find('Transfers'):
        need(r, 'currency')
        if not start <= day(need(r, 'reportDate')) <= end:
            raise ValueError('Transfer outside statement period')
    summary, forex = {}, ZERO
    for r in statement.find('FIFOPerformanceSummaryInBase'):
        category = r.get('assetCategory')
        if not category:
            continue  # All-asset total; avoid double counting.
        if category == 'CASH':
            forex += amount(r, 'totalRealizedPnl')
            continue
        if category != 'STK':
            raise ValueError('Unsupported realized-summary asset class')
        symbol = need(r, 'symbol')
        st = amount(r, 'realizedSTProfit') + amount(r, 'realizedSTLoss')
        lt = amount(r, 'realizedLTProfit') + amount(r, 'realizedLTLoss')
        if symbol in summary or abs(st + lt - amount(r, 'totalRealizedPnl')) > TOL:
            raise ValueError('Duplicate/inconsistent realized summary')
        summary[symbol] = (st, lt)
    if not summary:
        raise ValueError('Broker stock ST/LT summary is missing')
    supplemental = []
    for symbol in summary.keys() | totals.keys() | actions.keys():
        reported = summary.get(symbol, (ZERO, ZERO))
        delta = [reported[i] - totals[symbol][i] for i in (0, 1)]
        if any(abs(v) > TOL for v in delta):
            if symbol not in actions or abs(sum(delta) - actions[symbol]) > TOL:
                raise ValueError(f'Unreconciled broker summary for {symbol}')
            supplemental.append(dict(symbol=symbol, short_term=str(delta[0]), long_term=str(delta[1])))
        elif abs(actions[symbol]) > TOL:
            raise ValueError(f'Corporate-action gain missing from summary: {symbol}')

    realized.append(['Symbol', 'Description', 'Date/Time', 'Amount', 'Type'] + META + ['TaxCharacter'])
    payments = defaultdict(lambda: ZERO)
    payment_ids = set()
    for r in statement.find('CashTransactions'):
        currency, kind, when = need(r, 'currency'), need(r, 'type'), need(r, 'dateTime')
        ident = need(r, 'transactionID')
        if ident in payment_ids or currency not in cash or not start <= day(when) <= end:
            raise ValueError('Duplicate/unsupported/misdated cash transaction')
        payment_ids.add(ident)
        value = amount(r, 'amount')
        payments[currency, kind] += value
        if kind in ('Dividends', 'Payment In Lieu Of Dividends'):
            if currency != 'USD':
                raise ValueError('Non-USD security distributions need native-tax FX support')
            char = 'ordinary' if kind != 'Dividends' or r.get('dividendType') == 'Unqualified Dividend' else 'unknown'
            realized.append([r.get('symbol', ''), need(r, 'description'), when, value, kind] + meta + [char])
    for currency, values in cash.items():
        if currency == 'BASE_SUMMARY':
            continue
        for field, kind in [('Dividends', 'Dividends'), ('Broker Interest Paid and Received', 'Broker Interest Received'),
                            ('Withholding Tax', 'Withholding Tax'), ('Deposits/Withdrawals', 'Deposits/Withdrawals'),
                            ('Payment In Lieu', 'Payment In Lieu Of Dividends')]:
            total = payments[currency, kind]
            if field == 'Broker Interest Paid and Received':
                total += payments[currency, 'Broker Interest Paid']
            if abs(total - values[field]) > D('.01'):
                raise ValueError(f'Cash payments disagree with {currency} {field}')
    dates = [day(g['date']).isoformat() for g in groups]
    audit = dict(schema_version=VERSION, source_format='ibkr-flex-xml', account_id=account,
                 report_date=end.isoformat(), period_start=start.isoformat(), base_currency='USD',
                 open_lot_count=len(open_lots), sale_count=sum(g['direction'] == 'C' for g in groups),
                 closed_lot_count=sum(len(g['lots']) for g in groups),
                 first_trade=min(dates) if dates else None, last_trade=max(dates) if dates else None,
                 lot_pnl=str(sum((p for g in groups for _, p in g['lots']), ZERO)),
                 wash_adjustments=str(sum((p for g in groups for p in g['wash']), ZERO)),
                 trade_pnl=str(sum((g['pnl'] for g in groups), ZERO)),
                 detail_short_term=str(sum(v[0] for v in totals.values())),
                 detail_long_term=str(sum(v[1] for v in totals.values())),
                 reported_short_term=str(sum(v[0] for v in summary.values())),
                 reported_long_term=str(sum(v[1] for v in summary.values())),
                 summary_only=sorted(supplemental, key=lambda r: r['symbol']),
                 corporate_action_count=action_count, corporate_action_pnl=str(sum(actions.values())),
                 forex_pnl=str(forex), dividend_cash=str(payments['USD', 'Dividends']),
                 cash_report={c: {k: str(v) for k, v in values.items()} for c, values in cash.items()},
                 cad_usd=str(fx), fx_provenance='Report-end CAD/USD from XML ConversionRates. Native payment currencies retained in the source.')
    return csv_bytes(positions), csv_bytes(realized), audit


def write_bundle(source: Path, output: Path):
    pos, rea, audit = normalize(source)
    output.mkdir(parents=True, exist_ok=False)
    day = audit['report_date']
    files = {'statement': output / 'Household_Snapshot.xml',
             'positions': output / f'{day}.positions.csv',
             'realized': output / f'{day}.realized_ytd.csv'}
    files['statement'].write_bytes(source.read_bytes())
    files['positions'].write_bytes(pos)
    files['realized'].write_bytes(rea)
    audit['files'] = {k: {'path': p.name, 'sha256': sha(p)} for k, p in files.items()}
    manifest = output / f'{day}.activity.json'
    manifest.write_text(json.dumps(audit, indent=2) + '\n')
    return manifest


def verify_bundle(manifest: Path):
    native = _native('verify', manifest)
    if native is not None:
        return native
    audit = json.loads(manifest.read_text())
    if audit.get('schema_version') != VERSION or set(audit['files']) != {'statement', 'positions', 'realized'}:
        raise ValueError('Unsupported Flex bundle schema/files')
    if manifest.name != audit['report_date'] + '.activity.json':
        raise ValueError('Misdated Flex manifest')
    files = {}
    for key, entry in audit['files'].items():
        p = (manifest.parent / entry['path']).resolve()
        if p.parent != manifest.parent.resolve() or sha(p) != entry['sha256']:
            raise ValueError(f'Flex source/derivative changed or escaped bundle: {key}')
        files[key] = p
    if files['positions'].name != audit['report_date'] + '.positions.csv' or files['realized'].name != audit['report_date'] + '.realized_ytd.csv':
        raise ValueError('Misnamed Flex derivatives')
    pos, rea, expected = normalize(files['statement'])
    if (files['positions'].read_bytes() != pos or files['realized'].read_bytes() != rea
            or expected != {k: v for k, v in audit.items() if k != 'files'}):
        raise ValueError('Flex derivatives/audit differ from the source XML')
    return audit



def security_positions(manifest: Path):
    """Security metadata from the same verified Flex source, never a second feed."""
    native = _native('security', manifest)
    if native is not None:
        for row in native['positions']:
            row['value_usd'] = float(row['value_usd'])
        return native['audit'], native['positions']
    audit = verify_bundle(manifest)
    root = ET.fromstring((manifest.parent / audit['files']['statement']['path']).read_bytes())
    positions = {}
    fields = ('symbol', 'description', 'cusip', 'isin', 'conid', 'subCategory',
              'listingExchange', 'issuerCountryCode')
    for row in root.findall('./FlexStatements/FlexStatement/OpenPositions/OpenPosition'):
        key = need(row, 'conid')
        meta = {field: row.get(field, '') for field in fields}
        for required in ('description', 'subCategory', 'listingExchange'):
            need(row, required)
        if key not in positions:
            positions[key] = dict(meta, value_usd=ZERO)
        if any(positions[key][field] != meta[field] for field in fields):
            raise ValueError('Inconsistent security metadata across lots')
        positions[key]['value_usd'] += amount(row, 'positionValue')
    return audit, [{**r, 'value_usd': float(r['value_usd'])} for r in positions.values()]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('command', choices=['check', 'verify'])
    parser.add_argument('path', type=Path)
    args = parser.parse_args()
    report = normalize(args.path)[2] if args.command == 'check' else verify_bundle(args.path)
    print(json.dumps(report))


if __name__ == '__main__':
    try:
        main()
    except (ValueError, KeyError, OSError, ArithmeticError, ET.ParseError) as error:
        sys.exit(f'Flex validation failed: {error}')
