"""Consolidation — YTD tax position computation."""

from dataclasses import dataclass
from decimal import Decimal

from .types import RealizedTrade


@dataclass(frozen=True)
class YtdTaxPosition:
    """Year-to-date realized tax position with ST/LT breakdown."""

    st_gains: Decimal
    st_losses: Decimal
    lt_gains: Decimal
    lt_losses: Decimal

    @property
    def net_st(self) -> Decimal:
        return self.st_gains + self.st_losses

    @property
    def net_lt(self) -> Decimal:
        return self.lt_gains + self.lt_losses

    @property
    def net_total(self) -> Decimal:
        return self.net_st + self.net_lt


def bucket_pnl(
    items: tuple | list,
    pnl_attr: str = "realized_pnl",
    as_of=None,
) -> YtdTaxPosition:
    """Bucket items with a P&L value and is_long_term flag into ST/LT gains/losses.

    Works with any object that has `is_long_term: bool` and a Decimal P&L attribute.

    Args:
        items: Sequence of objects (RealizedTrade, TaxLot, etc.)
        pnl_attr: Name of the P&L attribute (e.g. "realized_pnl", "unrealized_pnl").
    """
    st_gains = Decimal(0)
    st_losses = Decimal(0)
    lt_gains = Decimal(0)
    lt_losses = Decimal(0)

    for item in items:
        pnl = getattr(item, pnl_attr)
        if item.is_long_term(as_of=as_of):
            if pnl >= 0:
                lt_gains += pnl
            else:
                lt_losses += pnl
        else:
            if pnl >= 0:
                st_gains += pnl
            else:
                st_losses += pnl

    return YtdTaxPosition(
        st_gains=st_gains,
        st_losses=st_losses,
        lt_gains=lt_gains,
        lt_losses=lt_losses,
    )


def portfolio_ytd(portfolio, facts=None) -> YtdTaxPosition:
    """One precedence rule for every view: shared ledger, broker summary, detail."""
    if facts is not None:
        from .shared_basis import shared_us_ytd
        return shared_us_ytd(facts)[0]
    if portfolio.reported_stock_ytd is not None:
        st, lt = portfolio.reported_stock_ytd
        zero = Decimal(0)
        return YtdTaxPosition(max(zero, st), min(zero, st), max(zero, lt), min(zero, lt))
    return compute_ytd_tax_position(portfolio.realized_trades, portfolio.wash_adjustments)


def compute_ytd_tax_position(
    realized_trades: tuple[RealizedTrade, ...],
    wash_adjustments: tuple = (),
) -> YtdTaxPosition:
    """Compute YTD realized tax position from realized trades.

    ``wash_adjustments`` (Portfolio.wash_adjustments) are losses IBKR
    disallowed under §1091; they add back, in character, so free room
    never counts a loss that is sitting in replacement-lot basis.
    """
    return bucket_pnl(tuple(realized_trades) + tuple(wash_adjustments),
                      pnl_attr="realized_pnl")
