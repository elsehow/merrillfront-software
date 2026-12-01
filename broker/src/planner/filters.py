"""Declarative, self-documenting filter predicates for tax lots.

This module provides a registry of filters that can be chained together
to query tax lots based on various criteria (gains/losses, holding period, etc.).

Usage:
    from src.planner.filters import FILTERS, query_lots

    # Discover available filters
    for name, f in FILTERS.items():
        print(f"{name}: {f.description}")

    # Chain filters to find short-term losses
    short_term_losses = query_lots(lots, ["losses", "short_term"])
"""

from dataclasses import dataclass
from typing import Callable

from .types import TaxLot


@dataclass
class Filter:
    """A named, documented filter for tax lots.

    Attributes:
        name: Unique identifier for the filter.
        description: Human-readable description of what the filter selects.
        fn: Function that takes a list of TaxLots and returns filtered TaxLots.
    """

    name: str
    description: str
    fn: Callable[[list[TaxLot]], list[TaxLot]]


FILTERS: dict[str, Filter] = {}


def filter(name: str, description: str):
    """Decorator to register a filter in the FILTERS registry.

    Args:
        name: Unique name for the filter (used in query_lots).
        description: Human-readable description of what the filter does.

    Returns:
        Decorator that registers the function and returns it unchanged.

    Example:
        @filter("my_filter", "Select lots matching some criteria")
        def my_filter(lots: list[TaxLot]) -> list[TaxLot]:
            return [lot for lot in lots if some_condition(lot)]
    """

    def decorator(fn: Callable[[list[TaxLot]], list[TaxLot]]):
        FILTERS[name] = Filter(name=name, description=description, fn=fn)
        return fn

    return decorator


@filter("losses", "Lots with unrealized losses")
def losses(lots: list[TaxLot]) -> list[TaxLot]:
    """Filter to lots with unrealized_pnl < 0."""
    return [lot for lot in lots if lot.unrealized_pnl < 0]


@filter("gains", "Lots with unrealized gains")
def gains(lots: list[TaxLot]) -> list[TaxLot]:
    """Filter to lots with unrealized_pnl > 0."""
    return [lot for lot in lots if lot.unrealized_pnl > 0]


@filter("short_term", "Lots held <= 1 year")
def short_term(lots: list[TaxLot]) -> list[TaxLot]:
    """Filter to lots where is_long_term is False (held one year or less)."""
    return [lot for lot in lots if not lot.is_long_term()]


@filter("long_term", "Lots held > 1 year")
def long_term(lots: list[TaxLot]) -> list[TaxLot]:
    """Filter to lots where is_long_term is True (held more than one year)."""
    return [lot for lot in lots if lot.is_long_term()]


@filter("converting_soon", "Short-term lots becoming long-term within 30 days")
def converting_soon(lots: list[TaxLot]) -> list[TaxLot]:
    """Filter to lots with days_until_long_term <= 30.

    Only includes lots that are still short-term but will become
    long-term within the next 30 days.
    """
    return [
        lot
        for lot in lots
        if lot.days_until_long_term() is not None and lot.days_until_long_term() <= 30
    ]


def query_lots(lots: list[TaxLot], filter_names: list[str]) -> list[TaxLot]:
    """Chain multiple filters to query tax lots.

    Filters are applied in order, with each filter receiving the output
    of the previous filter.

    Args:
        lots: List of TaxLots to filter.
        filter_names: List of filter names to apply in sequence.

    Returns:
        List of TaxLots that pass all filters.

    Raises:
        KeyError: If a filter name is not found in FILTERS registry.

    Example:
        # Find short-term losses for tax-loss harvesting
        short_term_losses = query_lots(lots, ["losses", "short_term"])

        long_term_gains = query_lots(lots, ["gains", "long_term"])
    """
    result = lots
    for name in filter_names:
        if name not in FILTERS:
            raise KeyError(
                f"Unknown filter: '{name}'. Available: {list(FILTERS.keys())}"
            )
        result = FILTERS[name].fn(result)
    return result
