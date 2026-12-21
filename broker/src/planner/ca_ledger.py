"""Canadian allowable-loss bank carried forward to a plan year.

Runtime basis and uncertain YTD values come from merrillfront. The optimizer
prices a separate Canadian ledger in joint_tax.py, which calls
``bank_before_year``. The tax program decides which years are replayed.
"""

from decimal import Decimal


def bank_before_year(bank: Decimal, replay, year: int, assessed_through: int | None) -> Decimal:
    """The balance at ``year``: the program replays the years after the
    assessed one and refuses a balance with no assessed year."""
    from .merrillfront_tax import canadian_loss_bank
    return canadian_loss_bank(bank, year, assessed_through, {y: replay.net_for_year(y) for y in replay.yearly})
