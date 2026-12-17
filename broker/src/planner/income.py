"""Projected investment income for planning and the offline broker."""

from dataclasses import dataclass
from decimal import Decimal

from . import clock
from .types import Portfolio


@dataclass(frozen=True)
class DividendView:
    """Dividend summary and projection."""

    ytd_total: Decimal
    projected_eoy: Decimal
    projected_qualified: Decimal = Decimal(0)
    projected_capital_gains: Decimal = Decimal(0)
    unclassified: Decimal = Decimal(0)
    broker_interest_ytd: Decimal = Decimal(0)

    @property
    def projected_investment_income(self) -> Decimal:
        """Dividend projection plus observed interest, with no invented future interest."""
        return self.projected_eoy + self.broker_interest_ytd


def compute_dividend_view(
    portfolio: Portfolio,
    dividend_rates: dict[str, Decimal] | None = None,
) -> DividendView:
    """Use trailing annual payments per share when supplied."""
    from .optimizer.native import invoke

    result = invoke('review', dict(
        kind='income', as_of=clock.today().isoformat(),
        exported=portfolio.export_date.isoformat() if portfolio.export_date else None,
        interest=portfolio.broker_interest_ytd, rates=dividend_rates or {},
        holdings=[(lot.symbol, lot.quantity) for lot in portfolio.lots],
        payments=[(d.symbol, d.date.isoformat(), d.amount, d.tax_character) for d in portfolio.dividends],
    ))
    return DividendView(**{key: Decimal(amount) for key, amount in result.items()})
