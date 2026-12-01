"""Loss reserve computation for future cash needs.

Estimates how much of the current loss budget should be reserved
to offset gains from future portfolio withdrawals.
"""

from dataclasses import dataclass
from decimal import Decimal

from .config import FutureCashNeed


@dataclass(frozen=True)
class ReserveEstimate:
    """Estimated loss reserve needed for future cash needs."""

    events: tuple[tuple[str, Decimal, Decimal], ...]  # (name, cash_needed, estimated_gains)
    total_cash_needs: Decimal
    total_estimated_gains: Decimal
    suggested_reserve: Decimal
    portfolio_gain_ratio: Decimal  # (total_value - total_cost) / total_value


def compute_loss_reserve(
    future_cash_needs: tuple[FutureCashNeed, ...],
    total_portfolio_value: Decimal,
    total_cost_basis: Decimal,
    gain_ratio: Decimal | None = None,
) -> ReserveEstimate:
    """Estimate loss reserve needed to offset gains from future withdrawals.

    Uses the portfolio's average gain ratio to estimate how much gain
    each withdrawal would trigger. The reserve = total estimated gains,
    i.e., the losses needed to offset those gains dollar-for-dollar.

    Args:
        future_cash_needs: Known future cash needs from config.
        total_portfolio_value: Current total portfolio market value.
        total_cost_basis: Total cost basis across all lots.
        gain_ratio: Pre-computed gain ratio (e.g. from Portfolio.gain_ratio).
            If None, computed from total_portfolio_value and total_cost_basis.

    Returns:
        ReserveEstimate with per-event breakdown and suggested total.
    """
    if total_portfolio_value <= 0:
        return ReserveEstimate(
            events=(),
            total_cash_needs=Decimal("0"),
            total_estimated_gains=Decimal("0"),
            suggested_reserve=Decimal("0"),
            portfolio_gain_ratio=Decimal("0"),
        )

    if gain_ratio is None:
        gain_ratio = max(Decimal("0"),
                         (total_portfolio_value - total_cost_basis) / total_portfolio_value)

    events = []
    total_cash = Decimal("0")
    total_gains = Decimal("0")

    for need in future_cash_needs:
        estimated_gains = need.amount * gain_ratio
        events.append((need.name, need.amount, estimated_gains))
        total_cash += need.amount
        total_gains += estimated_gains

    return ReserveEstimate(
        events=tuple(events),
        total_cash_needs=total_cash,
        total_estimated_gains=total_gains,
        suggested_reserve=total_gains,
        portfolio_gain_ratio=gain_ratio,
    )
