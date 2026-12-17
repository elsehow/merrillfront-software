"""Load a native Merrillfront report into broker planner domain types."""

from datetime import date, datetime
from decimal import Decimal
from pathlib import Path

from .merrillfront_facts import read_native
from .types import Cash, DividendPayment, Portfolio, RealizedTrade, TaxLot, WashAdjustment


class ParseError(Exception):
    """The broker report could not be loaded into valid domain types."""


def _parse_date(s: str) -> date:
    """Parse YYYYMMDD date string, ignoring optional ;HHMMSS suffix."""
    return datetime.strptime(s.split(";")[0], "%Y%m%d").date()


def load_portfolio(positions_path: Path, realized_path: Path, *, evidence_path: Path | None = None) -> Portfolio:
    """Load paired positions and realized exports with their source evidence."""
    try:
        arguments = (positions_path, realized_path)
        if evidence_path is not None:
            arguments += (evidence_path,)
        return _native_portfolio(read_native('portfolio', *arguments))
    except (ValueError, KeyError, TypeError, OSError, ArithmeticError) as error:
        raise ParseError(str(error)) from error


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
