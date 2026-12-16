"""Flex Query CSV loader for IBKR portfolio data.

Parses IBKR Flex Query CSV exports into domain types. The positions CSV has a
two-section format: cash balances at the top, followed by position rows.

CSV Format:
    "CurrencyPrimary","EndingCash","EndingCashSecurities","EndingCashCommodities"
    "USD","12345.67","12345.67","0"
    "Symbol","Quantity","MarkPrice",...
    "AAPL","10","150.00",...
"""

import csv
import re
from datetime import date, datetime
from decimal import Decimal
from pathlib import Path

from . import clock
from .types import Cash, DividendPayment, Portfolio, RealizedTrade, TaxLot, WashAdjustment

# -- Flex Query CSV schema constants --
# Header sentinel values that identify row types
_CASH_HEADER = "CurrencyPrimary"
_POSITION_HEADER = "Symbol"

# Pseudo-currency row in the cash section: the cross-currency total, already
# converted by IBKR into the account's base currency.
_BASE_SUMMARY_ROW = "BASE_SUMMARY"

_POSITION_COLS = (
    "Symbol", "Quantity", "CostBasisMoney", "MarkPrice",
    "OpenDateTime", "HoldingPeriodDateTime",
)

_TRADE_COLS = (
    "Symbol", "TradeDate", "Quantity", "FifoPnlRealized",
    "CostBasis", "OpenDateTime",
)

# Dividend section: identified by having a "Type" column at index 4
_DIVIDEND_SECTION_MARKER_COL = "Type"
_DIVIDEND_SECTION_MARKER_IDX = 4

# Regex to extract per-share dividend amount from IBKR description field
_DIVIDEND_PER_SHARE_RE = re.compile(r"USD\s+([\d.]+)\s+PER SHARE", re.IGNORECASE)


class ParseError(Exception):
    """CSV couldn't be parsed into valid domain types."""

    pass


def _is_numeric(s: str) -> bool:
    """Check if a string represents a number (int or decimal, possibly negative)."""
    try:
        Decimal(s)
        return True
    except (ValueError, ArithmeticError):
        return False


def _validate_columns(headers: list[str], required: tuple[str, ...], section: str):
    """Raise ParseError if required columns are missing."""
    missing = [c for c in required if c not in headers]
    if missing:
        raise ParseError(f"Missing columns in {section} section: {', '.join(missing)}")


def _parse_date(s: str) -> date:
    """Parse YYYYMMDD date string, ignoring optional ;HHMMSS suffix."""
    return datetime.strptime(s.split(";")[0], "%Y%m%d").date()


def _require_usd(row: dict[str, str]) -> None:
    """The model supports USD securities only; refuse mixed currency arithmetic."""
    for field in ("Currency", "CurrencyPrimary", "BaseCurrency", "AccountBaseCurrency"):
        currency = row.get(field)
        if currency and currency not in ("USD", "BASE_SUMMARY"):
            raise ParseError(f"Unsupported {field}={currency}: export USD securities in a USD-base account; foreign security tax basis requires dated FX conversion")


def _source_metadata(path: Path) -> tuple[date | None, list[str]]:
    headers = []
    report_dates = []
    base_verified = False
    currency_missing = False
    with path.open(newline="") as handle:
        current = []
        for cells in csv.reader(handle):
            if not cells:
                continue
            if cells[0] in ("Symbol", "CurrencyPrimary", "AccountId", "AccountID", "Date/Time"):
                current = cells
                headers.append(current)
                continue
            row = dict(zip(current, cells))
            if current and current[0] == "Symbol" and (row.get("Symbol") or row.get("Type")):
                if not (row.get("Currency") or row.get("CurrencyPrimary")):
                    currency_missing = True
            if row.get("BaseCurrency") or row.get("AccountBaseCurrency"):
                _require_usd({k: v for k, v in row.items() if k in ("BaseCurrency", "AccountBaseCurrency")})
                base_verified = True
            if row.get("ReportDate"):
                report_dates.append(_parse_date(row["ReportDate"]))
    stamp = re.match(r"(\d{4}-\d{2}-\d{2})", path.name)
    when = min(report_dates) if report_dates else date.fromisoformat(stamp[1]) if stamp else None
    warnings = []
    if not base_verified:
        warnings.append(f"{path.name}: USD account base currency is unverified; include BaseCurrency.")
    symbol_headers = [h for h in headers if h[0] == "Symbol"]
    if currency_missing or any(not ({"Currency", "CurrencyPrimary"} & set(h)) for h in symbol_headers):
        warnings.append(f"{path.name}: security/payment currency is unverified; include CurrencyPrimary.")
    if any("OpenDateTime" in h and "HoldingPeriodDateTime" not in h
           and not {'RecordType', 'TaxCharacter'} <= set(h) for h in symbol_headers):
        warnings.append(f"{path.name}: adjusted holding dates are missing; reconcile closed lots with IBKR and include HoldingPeriodDateTime.")
    if when is None:
        warnings.append(f"{path.name}: report date unavailable; include ReportDate or a YYYY-MM-DD filename.")
    return when, warnings


def _load_positions(positions_path: Path) -> tuple[Cash, list[TaxLot]]:
    """Parse positions CSV into cash balance and tax lots.

    The cash section carries one row per currency plus a BASE_SUMMARY row
    that IBKR has already converted to the account's base currency. We take
    BASE_SUMMARY as the total so foreign balances count in household wealth,
    and keep native currency units for funding and reporting. Exports without a
    BASE_SUMMARY row fall back to the USD row alone.

    Raises:
        ParseError: If no cash balance could be determined.
    """
    balances: dict[str, Decimal] = {}
    settled: dict[str, Decimal] = {}
    lots: list[TaxLot] = []

    with open(positions_path, newline="") as f:
        reader = csv.reader(f)
        current_headers: list[str] = []
        in_cash_section = False

        for raw_row in reader:
            if not raw_row:
                continue

            first_cell = raw_row[0]
            if first_cell in ('AccountId', 'AccountID'):
                current_headers = raw_row
                in_cash_section = False
                continue
            if first_cell in (_CASH_HEADER, _POSITION_HEADER):
                current_headers = raw_row
                in_cash_section = first_cell == _CASH_HEADER
                if first_cell == _POSITION_HEADER:
                    _validate_columns(current_headers, _POSITION_COLS, "positions")
                continue

            if not current_headers:
                continue

            row = dict(zip(current_headers, raw_row))

            if 'BaseCurrency' in current_headers or 'AccountBaseCurrency' in current_headers:
                _require_usd({k: v for k, v in row.items() if k in ('BaseCurrency', 'AccountBaseCurrency')})

            if in_cash_section:
                code, ending = row.get("CurrencyPrimary"), row.get("EndingCash")
                if code and ending and _is_numeric(ending):
                    balances[code] = Decimal(ending)
                    if 'SettledCash' in current_headers:
                        value = row.get('SettledCash', '')
                        if not value or not Decimal(value).is_finite():
                            raise ParseError('Missing/invalid settled cash in statement derivative')
                        settled[code] = Decimal(value)
                continue

            if row.get("Symbol"):
                _require_usd(row)
                if row.get("AssetClass") and row["AssetClass"] != "STK":
                    continue
                if not row.get("Quantity") or not _is_numeric(row["Quantity"]):
                    break

                lots.append(
                    TaxLot(
                        symbol=row["Symbol"],
                        quantity=Decimal(row["Quantity"]),
                        cost_basis=Decimal(row["CostBasisMoney"]),
                        open_date=_parse_date(row["OpenDateTime"]),
                        market_price=Decimal(row["MarkPrice"]),
                        holding_period_date=_parse_date(row["HoldingPeriodDateTime"] or row["OpenDateTime"]),
                        lot_id=row.get("LotID") or row.get("OriginatingTransactionID") or row.get("OriginatingOrderID") or None,
                        originating_reference=not row.get("LotID") and bool(
                            row.get("OriginatingTransactionID") or row.get("OriginatingOrderID")),
                    )
                )

    total = balances.pop(_BASE_SUMMARY_ROW, None)
    if total is None:
        total = balances.get("USD")
    if total is None:
        raise ParseError("No cash balance found in positions CSV")

    cash = Cash(
        currency="USD",
        amount=total,
        balances=tuple(sorted(balances.items())),
        settled_balances=tuple(sorted((c, v) for c, v in settled.items() if c != _BASE_SUMMARY_ROW)),
    )
    return cash, lots


def _load_realized_and_dividends(
    realized_path: Path,
) -> tuple[list[RealizedTrade], list[DividendPayment], list[WashAdjustment]]:
    """Parse realized trades CSV into trades and dividend payments."""
    realized: list[RealizedTrade] = []
    wash_raw: list[tuple[str, date, Decimal]] = []
    broker_wash: list[WashAdjustment] = []
    dividends: list[DividendPayment] = []

    with open(realized_path, newline="") as f:
        reader = csv.reader(f)
        current_headers: list[str] = []
        in_dividend_section = False

        for raw_row in reader:
            if not raw_row:
                continue

            if raw_row[0] in ('AccountId', 'AccountID'):
                current_headers = raw_row
                in_dividend_section = False
                continue

            if (raw_row[0] == _POSITION_HEADER
                    and len(raw_row) > _DIVIDEND_SECTION_MARKER_IDX
                    and raw_row[_DIVIDEND_SECTION_MARKER_IDX] == _DIVIDEND_SECTION_MARKER_COL):
                in_dividend_section = True
                current_headers = raw_row
                continue
            if raw_row[0] == _POSITION_HEADER:
                in_dividend_section = False
                current_headers = raw_row
                _validate_columns(current_headers, _TRADE_COLS, "realized trades")
                continue
            if not current_headers:
                continue

            row = dict(zip(current_headers, raw_row))

            _require_usd(row)
            if 'Symbol' not in current_headers:
                continue
            if in_dividend_section:
                if row.get("Type") not in ("Dividends", "Payment In Lieu Of Dividends", "Broker Interest Received") :
                    continue
                per_share = Decimal("0")
                match = _DIVIDEND_PER_SHARE_RE.search(row.get("Description", ""))
                if match:
                    per_share = Decimal(match.group(1))
                dividends.append(DividendPayment(
                    symbol=row["Symbol"],
                    date=_parse_date(row["Date/Time"]),
                    amount=Decimal(row["Amount"]),
                    per_share=per_share,
                    tax_character=("ordinary" if row.get("Type") != "Dividends"
                                   else row.get("TaxCharacter", "unknown")),
                ))
            else:
                if not row.get("Symbol"):
                    continue
                kind = row.get('RecordType')
                char = row.get('TaxCharacter') if kind in ('ClosedLot', 'ClosedLot*', 'WashSale') else None
                if kind and kind not in ('Trade', 'ClosedLot', 'ClosedLot*', 'WashSale'):
                    raise ParseError(f'Unsupported statement row type: {kind}')
                if kind in ('ClosedLot', 'ClosedLot*', 'WashSale') and char not in ('ST', 'LT'):
                    raise ParseError('Statement detail needs explicit broker ST/LT character')
                if kind == 'WashSale':
                    broker_wash.append(WashAdjustment(row['Symbol'], _parse_date(row['TradeDate']),
                                                      Decimal(row['FifoPnlRealized']), char == 'LT'))
                    continue
                if row.get("TradeID"):
                    # Trade-level rows duplicate the lot-level closes below,
                    # except opening rows carrying a realized figure: that
                    # is IBKR booking a wash-sale disallowance (IRC §1091)
                    # against the replacement buy. Keep those.
                    pnl = row.get("FifoPnlRealized") or "0"
                    if (kind != 'Trade' and row.get("Open/CloseIndicator") == "O"
                            and Decimal(pnl) != 0):
                        wash_raw.append((
                            row["Symbol"], _parse_date(row["TradeDate"]),
                            Decimal(pnl),
                        ))
                    continue
                if not row.get("OpenDateTime"):
                    continue
                realized.append(
                    RealizedTrade(
                        symbol=row["Symbol"],
                        trade_date=_parse_date(row["TradeDate"]),
                        quantity=Decimal(row["Quantity"]),
                        realized_pnl=Decimal(row["FifoPnlRealized"]),
                        cost_basis=Decimal(row["CostBasis"]),
                        open_date=_parse_date(row["OpenDateTime"]),
                        holding_period_date=_parse_date(row["HoldingPeriodDateTime"])
                        if row.get("HoldingPeriodDateTime") else None,
                        broker_tax_character=char,
                    )
                )

    return realized, dividends, broker_wash + _resolve_wash_adjustments(wash_raw, realized)


def _resolve_wash_adjustments(
    raw: list[tuple[str, date, Decimal]],
    realized: list[RealizedTrade],
    window_days: int = 30,
) -> list[WashAdjustment]:
    """Give each disallowed amount the character of the loss it reverses.

    §1091 pairs the replacement buy with a loss sale of the same symbol
    inside ±30 days; the reversal keeps that sale's ST/LT character. Where
    no lot-level loss sits in the window (an aggregated export), default
    to short-term — the optimizer nets ST and LT together anyway.
    """
    out: list[WashAdjustment] = []
    for symbol, when, amount in raw:
        nearby = [
            t for t in realized
            if t.symbol == symbol and t.realized_pnl < 0
            and abs((t.trade_date - when).days) <= window_days
        ]
        long_term = (
            min(nearby, key=lambda t: t.realized_pnl).is_long_term()
            if nearby else False
        )
        out.append(WashAdjustment(
            symbol=symbol, date=when, amount=amount, long_term=long_term,
        ))
    return out


def load_portfolio(
    positions_path: Path,
    realized_path: Path,
) -> Portfolio:
    """Load portfolio from Flex Query CSV exports.

    Args:
        positions_path: Path to positions CSV file (contains cash and positions).
        realized_path: Path to realized trades CSV file.

    Returns:
        Portfolio containing tax lots, cash, and realized trades.

    Raises:
        ParseError: If no USD cash balance found in positions CSV.
    """
    from .activity_source import load_activity
    from .merrillfront_facts import read_native
    try:
        native = read_native('portfolio', positions_path, realized_path)
        if native is not None:
            return _native_portfolio(native)
        activity = load_activity(realized_path)
        if activity and positions_path.resolve() != realized_path.with_name(activity['report_date'] + '.positions.csv').resolve():
            raise ValueError('Activity positions and realized sources must be the same report bundle')
    except (ValueError, KeyError, OSError) as error:
        raise ParseError(str(error)) from error
    cash, lots = _load_positions(positions_path)
    realized, dividends, wash = _load_realized_and_dividends(realized_path)

    for lot in lots:
        if not all(v.is_finite() for v in (lot.quantity, lot.market_price, lot.cost_basis)) or lot.quantity <= 0 or lot.market_price <= 0 or lot.cost_basis < 0:
            raise ParseError(f"Invalid or unsupported long-only position: {lot.symbol}")
    if not cash.amount.is_finite() or any(not a.is_finite() for _, a in cash.balances):
        raise ParseError("Cash balances must be finite")
    for trade in realized:
        if not all(v.is_finite() for v in (trade.quantity, trade.realized_pnl, trade.cost_basis)):
            raise ParseError(f"Invalid realized-trade amount: {trade.symbol}")
    if any(not d.amount.is_finite() for d in dividends):
        raise ParseError("Distribution amounts must be finite")
    positions_date, positions_warnings = _source_metadata(positions_path)
    realized_date, realized_warnings = _source_metadata(realized_path)
    warnings = positions_warnings + realized_warnings
    if positions_date and realized_date and positions_date != realized_date:
        warnings.append("Positions and realized-trade report dates do not match.")
    return Portfolio(
        lots=tuple(lots),
        cash=cash,
        realized_trades=tuple(realized),
        dividends=tuple(dividends),
        export_date=min(positions_date, realized_date) if positions_date and realized_date else None,
        data_warnings=tuple(warnings),
        price_as_of=positions_date.isoformat() if positions_date else None,
        wash_adjustments=tuple(wash),
        reported_stock_ytd=(Decimal(activity['reported_short_term']), Decimal(activity['reported_long_term'])) if activity else None,
        broker_interest_ytd=Decimal(activity['cash_report']['BASE_SUMMARY']['Broker Interest Paid and Received']) if activity else Decimal(0),
    )


def _native_portfolio(document):
    def rows(name, kind, decimals, dates):
        result = []
        for row in document[name]:
            for key in decimals:
                row[key] = Decimal(row[key])
            for key in dates:
                if row[key] is not None:
                    row[key] = date.fromisoformat(row[key])
            result.append(kind(**row))
        return tuple(result)

    cash = document['cash']
    return Portfolio(
        lots=rows('lots', TaxLot, ('quantity', 'cost_basis', 'market_price'),
                  ('open_date', 'holding_period_date')),
        cash=Cash(cash['currency'], Decimal(cash['amount']),
                  tuple((code, Decimal(amount)) for code, amount in cash['balances']),
                  tuple((code, Decimal(amount)) for code, amount in cash['settled_balances'])),
        realized_trades=rows('realized_trades', RealizedTrade,
                            ('quantity', 'realized_pnl', 'cost_basis'),
                            ('trade_date', 'open_date', 'holding_period_date')),
        dividends=rows('dividends', DividendPayment, ('amount', 'per_share'), ('date',)),
        export_date=date.fromisoformat(document['export_date']) if document['export_date'] else None,
        data_warnings=tuple(document['data_warnings']),
        price_as_of=document['price_as_of'],
        wash_adjustments=rows('wash_adjustments', WashAdjustment, ('amount',), ('date',)),
        reported_stock_ytd=tuple(map(Decimal, document['reported_stock_ytd']))
        if document['reported_stock_ytd'] is not None else None,
        broker_interest_ytd=Decimal(document['broker_interest_ytd']),
    )
