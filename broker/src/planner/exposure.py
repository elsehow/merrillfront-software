"""Exposure calculation for asset class allocation.

This module provides functions to calculate portfolio exposure by asset class
based on tax lots and symbol mappings. Composite funds (like VT) are split
proportionally according to their exposure weights.
"""

from decimal import Decimal

from .config import SymbolMapping
from .types import TaxLot


def calculate_exposure(
    lots: list[TaxLot],
    mapping: SymbolMapping,
) -> dict[str, Decimal]:
    """Calculate total exposure by asset class.

    Args:
        lots: Tax lots to analyze
        mapping: Symbol to asset class mapping

    Returns:
        Dict mapping asset class to total dollar exposure
    """
    exposure: dict[str, Decimal] = {}

    for lot in lots:
        symbol_exposure = mapping.get_exposure(lot.symbol)
        for asset_class, weight in symbol_exposure.items():
            value = lot.market_value * weight
            exposure[asset_class] = exposure.get(asset_class, Decimal("0")) + value

    return exposure


def primary_class(symbol: str, mapping: SymbolMapping) -> str:
    """Return the dominant asset class for a symbol."""
    exposure = mapping.get_exposure(symbol)
    return max(exposure, key=exposure.get)


def exposure_percentages(exposure: dict[str, Decimal]) -> dict[str, Decimal]:
    """Convert absolute exposure to percentages.

    Args:
        exposure: Dict mapping asset class to dollar exposure

    Returns:
        Dict mapping asset class to percentage (0-1)
    """
    total = sum(exposure.values())
    if total == 0:
        return {}
    return {k: v / total for k, v in exposure.items()}
