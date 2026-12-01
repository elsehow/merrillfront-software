"""An audit of observed Flex rows, not a replacement tax-character ledger.

Trade parents and closed lots are two views of the same sales. Bridge their
differences explicitly; never add both views or infer a wash-sale tax character
from a nearby trade. Keep the canonical merrillfront reference separate.
"""
import csv
import hashlib
from decimal import Decimal
from pathlib import Path
from typing import NotRequired, TypedDict

from .loader import ParseError, _parse_date
from .types import is_long_term_holding


class ReconciliationDifference(TypedDict):
    row: int
    symbol: str
    date: str
    parent_pnl: float
    lot_pnl: float
    difference: float


class SummaryOnlyGain(TypedDict):
    symbol: str
    short_term: float
    long_term: float


class RealizedReconciliation(TypedDict):
    source: str
    sha256: str
    sale_count: int
    closed_lot_count: int
    first_trade: str | None
    last_trade: str | None
    lot_pnl: float
    closing_adjustments: float
    opening_adjustments: float
    other_adjustments: float
    parent_pnl: float
    date_based_lt: float
    date_based_st: float
    dividend_cash: float
    differences: list[ReconciliationDifference]
    missing_adjusted_holding_dates: int
    tax_character_verified: bool
    resolution: str
    report_date: NotRequired[str]
    reported_short_term: NotRequired[float]
    reported_long_term: NotRequired[float]
    summary_only: NotRequired[list[SummaryOnlyGain]]
    forex_pnl: NotRequired[float]
    broker_interest: NotRequired[float]


def reconcile_realized(path: Path) -> RealizedReconciliation:
    from .activity_source import load_activity
    report = load_activity(path)
    if report is not None:
        return _statement_reconciliation(report)
    groups = []
    parent = None
    headers = []
    seen = set()
    payments = Decimal(0)
    for line, cells in enumerate(csv.reader(path.open(newline="")), 1):
        if not cells:
            continue
        if cells[0] in ('Symbol', 'AccountId', 'AccountID'):
            headers = cells
            parent = None
            continue
        row = dict(zip(headers, cells))
        if 'Symbol' not in headers:
            continue
        if 'Type' in headers:
            if row.get('Type') in ('Dividends', 'Payment In Lieu Of Dividends'):
                payments += Decimal(row.get('Amount') or 0)
            continue
        if not row.get('Symbol'):
            continue
        if 'FifoPnlRealized' not in headers or 'TradeID' not in headers:
            raise ParseError('YTD reconciliation needs Trades with TradeID and FifoPnlRealized.')
        if row['TradeID']:
            if row['TradeID'] in seen:
                raise ParseError(f'Duplicate TradeID at YTD row {line}; export one account at execution detail.')
            seen.add(row['TradeID'])
            parent = {'row': line, 'trade': row, 'lots': []}
            groups.append(parent)
        elif row.get('OpenDateTime'):
            if parent is None or any(row.get(k) != parent['trade'].get(k) for k in ('Symbol', 'TradeDate')):
                raise ParseError(f'Unmatched closed lot at YTD row {line}; preserve parent/lot report order.')
            parent['lots'].append(row)

    zero = Decimal(0)
    pnl = lambda r: Decimal(r.get('FifoPnlRealized') or 0)
    closing = [g for g in groups if g['trade'].get('Open/CloseIndicator') == 'C']
    lots = [r for g in closing for r in g['lots']]
    differences = []
    for group in closing:
        trade, children = group['trade'], group['lots']
        if not children or abs(abs(Decimal(trade['Quantity'])) - sum((abs(Decimal(r['Quantity'])) for r in children), zero)) > Decimal('.000001'):
            raise ParseError(f"Closed-lot quantities do not reconcile at YTD row {group['row']}.")
        diff = pnl(trade) - sum((pnl(r) for r in children), zero)
        if abs(diff) > Decimal('.00001'):
            differences.append({'row': group['row'], 'symbol': trade['Symbol'],
                                'date': _parse_date(trade['TradeDate']).isoformat(),
                                'parent_pnl': float(pnl(trade)),
                                'lot_pnl': float(sum((pnl(r) for r in children), zero)),
                                'difference': float(diff)})
    raw_lots = sum((pnl(r) for r in lots), zero)
    closing_pnl = sum((pnl(g['trade']) for g in closing), zero)
    opening_pnl = sum((pnl(g['trade']) for g in groups if g['trade'].get('Open/CloseIndicator') == 'O'), zero)
    other_pnl = sum((pnl(g['trade']) for g in groups if g['trade'].get('Open/CloseIndicator') not in ('O', 'C')), zero)
    lt = sum((pnl(r) for r in lots if is_long_term_holding(
        _parse_date(r.get('HoldingPeriodDateTime') or r['OpenDateTime']), _parse_date(r['TradeDate']))), zero)
    dates = [_parse_date(g['trade']['TradeDate']).isoformat() for g in groups]
    values = [raw_lots, closing_pnl, opening_pnl, other_pnl, lt, payments]
    if not all(v.is_finite() for v in values):
        raise ParseError('Non-finite YTD reconciliation amount.')
    return {'source': path.name, 'sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
            'sale_count': len(closing), 'closed_lot_count': len(lots),
            'first_trade': min(dates) if dates else None, 'last_trade': max(dates) if dates else None,
            'lot_pnl': float(raw_lots), 'closing_adjustments': float(closing_pnl - raw_lots),
            'opening_adjustments': float(opening_pnl), 'other_adjustments': float(other_pnl),
            'parent_pnl': float(closing_pnl + opening_pnl + other_pnl),
            'date_based_lt': float(lt), 'date_based_st': float(raw_lots - lt),
            'dividend_cash': float(payments), 'differences': differences,
            'missing_adjusted_holding_dates': sum('HoldingPeriodDateTime' not in r for r in lots),
            'tax_character_verified': False,
            'resolution': 'Provide the same-period IBKR Realized & Unrealized Performance Summary with realized short-term/long-term profit and loss, plus closed-lot and wash-sale details. The arithmetic bridge alone does not verify tax character.'}


def _statement_reconciliation(r: dict) -> RealizedReconciliation:
    """The broker explicitly supplied character; summary scope is separate."""
    source = r['files']['statement']
    return {'source': Path(source['path']).name, 'sha256': source['sha256'],
            'sale_count': r['sale_count'], 'closed_lot_count': r['closed_lot_count'],
            'first_trade': r['first_trade'], 'last_trade': r['last_trade'],
            'lot_pnl': float(r['lot_pnl']), 'closing_adjustments': float(r['wash_adjustments']),
            'opening_adjustments': 0, 'other_adjustments': 0,
            'parent_pnl': float(r['trade_pnl']),
            'date_based_lt': float(r['detail_long_term']), 'date_based_st': float(r['detail_short_term']),
            'dividend_cash': float(r['dividend_cash']), 'differences': [],
            'missing_adjusted_holding_dates': 0, 'tax_character_verified': True,
            'resolution': ('Broker-reported stock ST/LT reconciles to executions, closed lots, wash adjustments and corporate actions in the single Flex XML.' if r.get('schema_version') == 2 else
                          'Broker-reported stock short/long-term totals are used in the shared tax ledger. '
                          'Every traded symbol reconciles by character after explicit wash-sale adjustments. '
                          'Gains listed as summary-only have no event details in this statement; those records are still needed for the Canadian transaction ledger.'),
            'report_date': r['report_date'],
            'reported_short_term': float(r['reported_short_term']),
            'reported_long_term': float(r['reported_long_term']),
            'summary_only': [{'symbol': g['symbol'], 'short_term': float(g['short_term']),
                              'long_term': float(g['long_term'])} for g in r['summary_only']],
            'forex_pnl': float(r['forex_pnl']),
            'broker_interest': float(r['cash_report']['BASE_SUMMARY']['Broker Interest Paid and Received'])}
