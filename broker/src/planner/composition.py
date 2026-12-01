"""Adapt existing broker Portfolio values to the shared native projection.

No quotes, source refresh, geography target, or local scoring implementation.
The caller explicitly supplies every account in the intended projection scope.
"""
from collections.abc import Mapping, Sequence
from datetime import date

from .types import Portfolio


def marked_holdings(portfolios: Sequence[Portfolio], security_classes: Mapping[str, str]):
    """Use existing marked lot values and USD base cash, without rounding."""
    holdings = []
    for portfolio in portfolios:
        if portfolio.cash.currency != 'USD':
            raise ValueError('Composition projection requires USD-valued portfolios')
        for lot in portfolio.lots:
            asset_class = security_classes.get(lot.symbol)
            if asset_class not in ('Equity', 'Reit', 'Bond'):
                raise ValueError('Missing native asset classification for ' + lot.symbol)
            holdings.append(dict(symbol=lot.symbol, asset_class=asset_class, value_usd=str(lot.market_value)))
        holdings.append(dict(symbol='USD', asset_class='Cash', value_usd=str(portfolio.cash.amount)))
    return holdings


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
