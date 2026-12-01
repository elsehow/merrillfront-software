"""Cash-flow-aware bond reserve computation.

PROBLEM:
    A mechanical rebalancer that sees bonds overweight will sell them to
    buy equities. But if a large cash outflow is coming (tax bill,
    planned withdrawal), those bonds will be needed to fund it. Selling
    bonds now only to sell equities later to fund the outflow is
    suboptimal — it generates unnecessary tax events and transaction costs.

SOLUTION:
    Before deciding whether to sell overweight bonds, compute how much
    bond overweight should be PRESERVED to cover upcoming cash needs.

    The algorithm walks all expected cash events (inflows and outflows)
    chronologically within a configurable horizon. It tracks a running
    balance — inflows add, outflows subtract. The deepest negative point
    in that walk is the "max shortfall": the worst-case liquidity gap
    before inflows cover it.

    That max shortfall is the amount of bond overweight to preserve.
    Only the EXCESS overweight (beyond the reserve) is eligible for
    rebalancing sells.

LITERATURE:
    - Jones et al. (2009) "Integrating Asset-Liability Risk Management
      with Portfolio Optimization for Individual Investors" — cash-flow
      matching a portion of the portfolio within the optimization.
    - Golts (2021) "4×4 Asset Allocation" — explicit liquidity bucket
      sized to the cash flow schedule.
    - Li et al. (2019) "Multi-period ALM with cash flows and probability
      constraints" — cash flows fundamentally alter the efficient frontier.

WHAT THIS DOES NOT DO:
    - Does not model uncertainty in cash flow timing/amounts. It trusts
      the config values. If a cash flow might slip, model the conservative
      case (push the date out or remove the inflow).
    - Does not increase the bond target when underweight + big outflow
      coming. It only suppresses selling the existing overweight.
"""

from datetime import date, timedelta
from decimal import Decimal

from ..config import FutureCashNeed


def compute_cashflow_bond_reserve(
    outflows: tuple[FutureCashNeed, ...],
    inflows: tuple[FutureCashNeed, ...],
    as_of: date,
    horizon_months: int = 12,
) -> Decimal:
    """Compute how much bond overweight to preserve for upcoming cash needs.

    Walks every flow inside the horizon in date order, accumulating a signed
    running balance (inflows add, outflows subtract), and returns the
    magnitude of the deepest dip below zero.

    Args:
        outflows: Expected cash outflows (withdrawals, tax bills, etc.).
        inflows: Expected cash inflows (savings, condo proceeds, etc.).
        as_of: Reference date (typically today). Flows before this are ignored.
        horizon_months: How far ahead to look. Default 12 months.

    Returns:
        Decimal >= 0: the amount of bond overweight to preserve.
        Zero means no reserve needed (inflows cover outflows in time).

    Same-date flows settle inflow-first — money arrives before it leaves on
    the same day. The horizon cutoff uses a 30-days-per-month approximation.
    """
    cutoff = as_of + timedelta(days=horizon_months * 30)

    # (date, order, signed_amount) — order 0 = inflow, 1 = outflow, so the
    # sort settles same-date inflows first.
    events: list[tuple[date, int, Decimal]] = []
    for flow in inflows:
        if as_of <= flow.target_date <= cutoff:
            events.append((flow.target_date, 0, flow.amount))
    for flow in outflows:
        if as_of <= flow.target_date <= cutoff:
            events.append((flow.target_date, 1, -flow.amount))
    events.sort(key=lambda e: (e[0], e[1]))

    balance = Decimal(0)
    worst = Decimal(0)
    for _, _, amount in events:
        balance += amount
        if balance < worst:
            worst = balance
    return -worst
