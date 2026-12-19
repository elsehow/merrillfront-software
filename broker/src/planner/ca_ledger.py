"""Canadian allowable-loss bank carried forward to a plan year.

Runtime basis and uncertain YTD values come from merrillfront. The optimizer
prices a separate Canadian ledger in joint_tax.py, which calls
``bank_before_year``. Assessed years are not debited again.
"""

from decimal import Decimal


def bank_before_year(bank: Decimal, replay, year: int, assessed_through: int | None) -> Decimal:
    """An assessed balance already contains activity through its tax year."""
    from .merrillfront_tax import canadian_loss_bank
    if assessed_through is None and bank > 0:
        raise ValueError("Canadian loss-bank assessment year is missing")
    later = [replay.net_for_year(y) for y in sorted(replay.yearly) if (assessed_through or 0) < y < year]
    return canadian_loss_bank(bank, later) if later else bank
