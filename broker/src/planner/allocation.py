"""Allocation view computation."""

from dataclasses import dataclass
from decimal import Decimal

from .config import SymbolMapping
from .exposure import calculate_exposure, exposure_percentages
from .types import Portfolio


@dataclass(frozen=True)
class AllocationRow:
    """One row of the allocation comparison table."""

    asset_class: str
    actual_pct: Decimal
    target_pct: Decimal
    diff_pct: Decimal  # actual - target
    actual_dollars: Decimal
    target_dollars: Decimal
    diff_dollars: Decimal


def compute_allocation_view(
    portfolio: Portfolio,
    mapping: SymbolMapping,
    target_allocation: dict[str, Decimal],
) -> dict[str, AllocationRow]:
    """Compute actual vs target allocation for each asset class."""
    total_value = portfolio.total_value
    exposure = calculate_exposure(list(portfolio.lots), mapping)
    exposure["Cash"] = portfolio.cash.amount
    actual_pcts = {name: amount / total_value if total_value > 0 else Decimal(0)
                   for name, amount in exposure.items()}

    all_classes = set(target_allocation.keys()) | set(actual_pcts.keys())
    rows: dict[str, AllocationRow] = {}

    for ac in sorted(all_classes):
        actual_pct = actual_pcts.get(ac, Decimal("0"))
        target_pct = target_allocation.get(ac, Decimal("0"))
        actual_dollars = exposure.get(ac, Decimal("0"))
        target_dollars = total_value * target_pct

        rows[ac] = AllocationRow(
            asset_class=ac,
            actual_pct=actual_pct,
            target_pct=target_pct,
            diff_pct=actual_pct - target_pct,
            actual_dollars=actual_dollars,
            target_dollars=target_dollars,
            diff_dollars=actual_dollars - target_dollars,
        )

    return rows
