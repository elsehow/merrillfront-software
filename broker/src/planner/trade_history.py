"""Load an explicitly selected private normalized trade-history record.

The historical ACB replay consumes these rows with the selected reset snapshot
and positions. The shared-facts route uses Merrillfront's bound basis evidence.
No history is discovered in the working directory or installed software.
"""

from dataclasses import dataclass
from datetime import date, datetime
from decimal import Decimal
from pathlib import Path

import csv

# Sentinel open_date for aggregated 1099 rows ("Various" / blank): the
# acquisition dates are unknown. The replay resolves the ambiguity by
# snapshot membership — see build_acb_pools_exact.
VARIOUS = None

@dataclass(frozen=True)
class HistoricalSale:
    """One sale row from the canonical record. USD, contemporaneous units."""

    symbol: str
    sale_date: date
    quantity: Decimal
    proceeds_usd: Decimal
    cost_usd: Decimal  # US-reported basis (may carry US wash adjustments)
    open_date: date | None  # None == VARIOUS (aggregated / unknown)
    account: str
    source_file: str


def load_normalized_sales(path: Path | None = None) -> tuple[HistoricalSale, ...]:
    """Load explicit history; missing evidence is not an empty trading history."""
    if path is None:
        from .runtime import location
        path = location('IBKR_TRANSITION_HISTORY')
    if not path.is_absolute():
        raise ValueError('Trade history requires an absolute private input path')
    out: list[HistoricalSale] = []
    with path.open() as fh:
        for r in csv.DictReader(fh):
            raw_open = r["open_date"]
            open_date = (None if raw_open == "VARIOUS"
                         else datetime.strptime(raw_open, "%Y-%m-%d").date())
            out.append(HistoricalSale(
                symbol=r["symbol"],
                sale_date=datetime.strptime(r["sale_date"], "%Y-%m-%d").date(),
                quantity=Decimal(r["quantity"]),
                proceeds_usd=Decimal(r["proceeds_usd"]),
                cost_usd=Decimal(r["cost_usd"]),
                open_date=open_date,
                account=r["account"],
                source_file=r["source_file"],
            ))
    return tuple(out)


def sales_from_realized_trades(realized_trades) -> tuple[HistoricalSale, ...]:
    """Adapt the live IBKR RealizedTrade records (current-year Flex CSV)
    into HistoricalSale rows so the exact replay can extend the retained
    history through today without waiting for the year to close."""
    out = []
    for t in realized_trades:
        cost = abs(t.cost_basis)
        out.append(HistoricalSale(
            symbol=t.symbol,
            sale_date=t.trade_date,
            quantity=t.quantity,
            proceeds_usd=cost + t.realized_pnl,
            cost_usd=cost,
            open_date=t.open_date,
            account="ibkr",
            source_file="Realized_Trades_YTD.csv",
        ))
    return tuple(out)
