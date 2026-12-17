"""Adapt existing broker Portfolio values to the shared native projection.

No quotes, source refresh, geography target, or local scoring implementation.
The caller explicitly supplies every account in the intended projection scope.
"""
from collections.abc import Mapping, Sequence
from datetime import date

from .merrillfront_facts import lot_mark, read_native
from .types import Portfolio


def marked_holdings(portfolios: Sequence[Portfolio], security_classes: Mapping[str, str]):
    """Use existing marked lot values and USD base cash, without rounding."""
    return read_native('valuation', 'marked-holdings', '-', body=dict(
        classes=dict(security_classes),
        portfolios=[dict(currency=portfolio.cash.currency, cash=str(portfolio.cash.amount),
                         lots=[lot_mark(lot) for lot in portfolio.lots]) for portfolio in portfolios],
    ))


def project(portfolios: Sequence[Portfolio], security_classes: Mapping[str, str], *,
            bundle, direct_rows, allocation, binary, today: date, target_basis, identity_basis,
            target_fund='VT', additional_holdings=(), security_master=None):
    """Delegate all company/allocation arithmetic to the shared native engine.

    additional_holdings represents explicitly supplied non-broker accounts in
    the same USD basis. Missing account composition must stay an unresolved
    instrument, not an implicitly assumed VT holding.
    """
    from .merrillfront_trades import module
    holdings = marked_holdings(portfolios, security_classes) + list(additional_holdings)
    return module('composition').project(bundle, holdings, direct_rows, allocation,
        binary=binary, today=today, target_fund=target_fund, target_basis=target_basis,
        identity_basis=identity_basis, security_master=security_master)
