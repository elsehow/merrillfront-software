"""Exposure calculation for asset class allocation.

This module provides functions to calculate portfolio exposure by asset class
based on tax lots and symbol mappings. Composite funds (like VT) are split
proportionally according to their exposure weights.
"""

from decimal import Decimal

from .config import SymbolMapping
from .merrillfront_facts import lot_mark, read_native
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
    weights = {symbol: list(mapping.get_exposure(symbol).items())
               for symbol in dict.fromkeys(lot.symbol for lot in lots)}
    response = read_native('valuation', 'exposure', '-', body=dict(lots=[lot_mark(lot) for lot in lots], weights=weights))
    return {asset: Decimal(value) for asset, value in response}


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
    response = read_native('valuation', 'percentages', '-', body=list(exposure.items()))
    return {asset: Decimal(value) for asset, value in response}
