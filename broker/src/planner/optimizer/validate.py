"""Transport the preliminary trade proposal to the shared verifier."""

from dataclasses import dataclass

from ..config import Config
from ..instruments import NON_TRADABLE
from ..merrillfront_tax import _wire
from ..types import Portfolio
from .trade_plan import TradePlan, _action_mark


@dataclass(frozen=True)
class Violation:
    """A single trade-plan constraint violation."""

    kind: str
    message: str


def validate_plan(
    plan: TradePlan, blocked_buys: frozenset[str] = frozenset(),
    portfolio: Portfolio | None = None, config: Config | None = None,
) -> list[Violation]:
    """Check a marked proposal before the independent rounded-order review."""
    from .native import invoke

    source = None
    if portfolio is not None:
        source = dict(
            cash_usd=portfolio.cash.usd_balance,
            min_cash_reserve=config.min_cash_reserve if config is not None else 0,
            lots=[dict(symbol=lot.symbol, quantity=lot.quantity, price=lot.market_price,
                       basis=lot.cost_basis) for lot in portfolio.lots],
        )
    request = dict(
        sells=[dict(symbol=sell.symbol, lot=sell.lot_idx, quantity=sell.quantity,
                    pnl=sell.pnl, mark=_action_mark(sell, sell.market_value)) for sell in plan.sells],
        buys=[dict(symbol=buy.symbol, mark=_action_mark(buy, buy.dollars)) for buy in plan.buys],
        opening=plan.allocation_before, allocation=plan.post_trade_allocation,
        anchor=plan.allocation_anchor, tolerance=plan.allocation_tolerance,
        bond_floor=plan.cashflow_bond_floor, gross_gains=plan.total_gains_realized,
        gross_losses=plan.total_losses_harvested, transaction_cost=plan.transaction_cost,
        blocked_buys=sorted(blocked_buys), non_tradable=sorted(NON_TRADABLE), source=source,
    )
    try:
        request = _wire(request)
    except ValueError:
        return [Violation('invalid_input', 'Continuous proposal contains a non-finite amount')]
    return [Violation(**violation) for violation in invoke('validate_continuous', request)]
