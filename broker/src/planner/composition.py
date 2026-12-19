"""Adapt existing broker Portfolio values to the shared native valuation.

No quotes, source refresh, geography target, or local scoring implementation.
The caller explicitly supplies every account in the intended scope.
"""
from collections.abc import Mapping, Sequence

from .merrillfront_facts import lot_mark, read_native
from .types import Portfolio


def marked_holdings(portfolios: Sequence[Portfolio], security_classes: Mapping[str, str]):
    """Use existing marked lot values and USD base cash, without rounding."""
    return read_native('valuation', 'marked-holdings', '-', body=dict(
        classes=dict(security_classes),
        portfolios=[dict(currency=portfolio.cash.currency, cash=str(portfolio.cash.amount),
                         lots=[lot_mark(lot) for lot in portfolio.lots]) for portfolio in portfolios],
    ))
