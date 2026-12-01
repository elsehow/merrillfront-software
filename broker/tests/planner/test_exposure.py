"""Tests for exposure calculation."""

from datetime import date
from decimal import Decimal
from pathlib import Path

import pytest

from src.planner.config import load_symbol_mapping
from src.planner.exposure import calculate_exposure, exposure_percentages, primary_class
from src.planner.types import TaxLot


def make_lot(symbol: str, market_value: Decimal) -> TaxLot:
    """Create a TaxLot with quantity=1 and market_price=market_value."""
    return TaxLot(
        symbol=symbol,
        quantity=Decimal("1"),
        cost_basis=market_value,  # Use market_value as cost_basis for simplicity
        open_date=date.today(),
        market_price=market_value,
        holding_period_date=date.today(),
    )


class TestCalculateExposure:
    """Tests for calculate_exposure function."""

    def test_single_fund_exposure(self, tmp_path: Path):
        """VTI with $10000 -> US: $10000."""
        mapping_yaml = tmp_path / "symbol_mapping.yaml"
        mapping_yaml.write_text("""
VTI:
  US: 1.0

_default_stock:
  US: 1.0
""")
        mapping = load_symbol_mapping(mapping_yaml)
        lots = [make_lot("VTI", Decimal("10000"))]

        exposure = calculate_exposure(lots, mapping)

        assert exposure["US"] == Decimal("10000")

    def test_composite_fund_exposure(self, tmp_path: Path):
        """VT with $10000 -> US: $6000, Intl: $4000 (based on 60/40 split)."""
        mapping_yaml = tmp_path / "symbol_mapping.yaml"
        mapping_yaml.write_text("""
VT:
  US: 0.60
  INTL: 0.40

_default_stock:
  US: 1.0
""")
        mapping = load_symbol_mapping(mapping_yaml)
        lots = [make_lot("VT", Decimal("10000"))]

        exposure = calculate_exposure(lots, mapping)

        assert exposure["US"] == Decimal("6000")
        assert exposure["INTL"] == Decimal("4000")

    def test_multiple_lots_aggregate(self, tmp_path: Path):
        """VTI $6000 + VXUS $4000 -> US: $6000, Intl: $4000."""
        mapping_yaml = tmp_path / "symbol_mapping.yaml"
        mapping_yaml.write_text("""
VTI:
  US: 1.0

VXUS:
  INTL: 1.0

_default_stock:
  US: 1.0
""")
        mapping = load_symbol_mapping(mapping_yaml)
        lots = [
            make_lot("VTI", Decimal("6000")),
            make_lot("VXUS", Decimal("4000")),
        ]

        exposure = calculate_exposure(lots, mapping)

        assert exposure["US"] == Decimal("6000")
        assert exposure["INTL"] == Decimal("4000")

    def test_unknown_stock_uses_default(self, tmp_path: Path):
        """AAPL uses _default_stock mapping."""
        mapping_yaml = tmp_path / "symbol_mapping.yaml"
        mapping_yaml.write_text("""
VTI:
  US: 1.0

_default_stock:
  US: 1.0
""")
        mapping = load_symbol_mapping(mapping_yaml)
        lots = [make_lot("AAPL", Decimal("5000"))]

        exposure = calculate_exposure(lots, mapping)

        assert exposure["US"] == Decimal("5000")


class TestExposurePercentages:
    """Tests for exposure_percentages function."""

    def test_calculates_percentages(self):
        """Converts absolute exposure to 0-1 percentages."""
        exposure = {
            "US": Decimal("6000"),
            "INTL": Decimal("4000"),
        }

        percentages = exposure_percentages(exposure)

        assert percentages["US"] == Decimal("0.6")
        assert percentages["INTL"] == Decimal("0.4")


class TestPrimaryClass:
    """Tests for primary_class helper."""

    def test_single_class_fund(self, tmp_path: Path):
        mapping_yaml = tmp_path / "mapping.yaml"
        mapping_yaml.write_text("""
VTI:
  US: 1.0
_default_stock:
  US: 1.0
""")
        mapping = load_symbol_mapping(mapping_yaml)
        assert primary_class("VTI", mapping) == "US"

    def test_composite_fund_returns_dominant(self, tmp_path: Path):
        mapping_yaml = tmp_path / "mapping.yaml"
        mapping_yaml.write_text("""
VT:
  US: 0.60
  INTL: 0.40
_default_stock:
  US: 1.0
""")
        mapping = load_symbol_mapping(mapping_yaml)
        assert primary_class("VT", mapping) == "US"

    def test_unknown_stock_uses_default(self, tmp_path: Path):
        mapping_yaml = tmp_path / "mapping.yaml"
        mapping_yaml.write_text("""
_default_stock:
  US: 1.0
""")
        mapping = load_symbol_mapping(mapping_yaml)
        assert primary_class("AAPL", mapping) == "US"
