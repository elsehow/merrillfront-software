from __future__ import annotations
"""YAML configuration loading for the IBKR portfolio planner.

This module provides functions to load two configuration files:
- config.yaml: General settings, including the `rebalancing_rule` section
- symbol_mapping.yaml: Symbol to asset class exposure mappings
"""

from dataclasses import dataclass
from decimal import Decimal
from pathlib import Path
from typing import Any

import yaml

from .facts import Facts, load_facts, active_export_pair


@dataclass(frozen=True)
class Config:
    """Main configuration for the portfolio planner.

    Attributes:
        eligible_funds: List of fund symbols eligible for purchase.
        tolerance: Rebalancing tolerance threshold.
        max_data_staleness_days: Maximum age of portfolio data in days.
        facts: Where the shared facts were read from (merrillfront's plan),
            or None for a config with no ``facts:`` block (test fixtures).
        data_paths: The NEWEST export pair at load time, derived from
            ``facts`` — never configured directly. The web layer re-resolves
            the pair on every poll; CLI runs are one-shot so this is enough.
    """

    eligible_funds: list[str]
    tolerance: Decimal
    max_data_staleness_days: int
    loss_carryforward_st: Decimal = Decimal("0")
    loss_carryforward_lt: Decimal = Decimal("0")
    canada_net_capital_loss_cad: Decimal = Decimal("0")
    canada_loss_bank_as_of_year: int | None = None
    facts: Facts | None = None
    data_paths: dict[str, str] | None = None
    # The policy's rebalancing rule exactly as the rule's own parser returns it
    # (`finplan-rebalance`, operation `rebalancing_rule`), with its digest; absent,
    # no basket can be proposed. Python reads no key of it but fund names and fees.
    rebalancing_rule: dict | None = None
    rebalancing_rule_sha256: str | None = None


@dataclass
class SymbolMapping:
    """Mapping from symbols to asset class exposures.

    Attributes:
        _mappings: Symbol to exposure dict mapping.
        _default: Default exposure for unknown symbols.
        _strict: If True, raise KeyError for unknown symbols.
    """

    _mappings: dict[str, dict[str, Decimal]]
    _default: dict[str, Decimal]
    _strict: bool

    def get_exposure(self, symbol: str) -> dict[str, Decimal]:
        """Get the asset class exposure for a symbol.

        Args:
            symbol: The ticker symbol to look up.

        Returns:
            Dict mapping asset classes to exposure weights (summing to 1.0).

        Raises:
            KeyError: If symbol is unknown and _strict is True.
        """
        if symbol in self._mappings:
            return self._mappings[symbol]
        if self._strict:
            raise KeyError(f"Unknown symbol '{symbol}' and _strict=true")
        return self._default


def _dec(value, default=0) -> Decimal:
    """Convert a numeric value to Decimal, with a default fallback."""
    if value is None:
        return Decimal(str(default))
    return Decimal(str(value))


def _to_decimal_dict(d: dict[str, Any]) -> dict[str, Decimal]:
    """Convert a dict with numeric values to Decimal values."""
    return {k: Decimal(str(v)) for k, v in d.items()}


def load_config(path: Path) -> Config:
    """Load the main configuration from a YAML file.

    Args:
        path: Path to the config.yaml file.

    Returns:
        Config object with all settings loaded.
    """
    with open(path) as f:
        data = yaml.safe_load(f)

    eligible = data.get("eligible_funds", [])
    if not eligible:
        raise ValueError("config.yaml must specify at least one eligible_fund")


    # The observed facts moved to merrillfront's household.yaml on 2026-09-01
    # (src/planner/facts.py). A lingering copy here would be exactly the
    # silent drift that move was for, so the old keys are an error, not a
    # fallback.
    for moved in ("rule", "min_cash_reserve", "ibkr"):
        if moved in data:
            raise ValueError(
                f"config.yaml: `{moved}` moved into the `rebalancing_rule` section "
                "(settings, fees and replacements) — remove it")
    for moved in ("data_paths", "loss_carryforward", "canada"):
        if moved in data:
            raise ValueError(
                f"config.yaml: `{moved}` moved to merrillfront's "
                "config/household.yaml (read via the `facts:` block) — remove it")
    facts: Facts | None = None
    data_paths: dict[str, str] | None = None
    facts_raw = data.get("facts")
    if facts_raw:
        plan_path = (path.parent / facts_raw["household_plan"]).resolve()
        import os
        from .runtime import location
        if os.environ.get('MERRILLFRONT_PLAN') and plan_path != location('MERRILLFRONT_PLAN'):
            raise ValueError('IBKR facts and Merrillfront must select the same household plan')
        facts = load_facts(plan_path, facts_raw["account"])
        positions, realized = active_export_pair(facts)
        data_paths = {"positions": str(positions), "realized": str(realized)}

    rule = {}
    if data.get("rebalancing_rule") is not None:
        from .merrillfront_tax import _wire
        from .optimizer.native import invoke
        checked = invoke("rebalancing_rule", _wire(data["rebalancing_rule"]))
        rule = dict(rebalancing_rule=checked["rebalancing_rule"],
                    rebalancing_rule_sha256=checked["rebalancing_rule_sha256"])

    return Config(
        eligible_funds=eligible,
        tolerance=_dec(data.get("tolerance"), 0.01),
        max_data_staleness_days=data.get("max_data_staleness_days", 2),
        loss_carryforward_st=facts.us_carryforward_st if facts else Decimal("0"),
        loss_carryforward_lt=facts.us_carryforward_lt if facts else Decimal("0"),
        canada_loss_bank_as_of_year=facts.ca_loss_bank_as_of_year if facts else None,
        canada_net_capital_loss_cad=(
            facts.ca_net_capital_loss_cad if facts else Decimal("0")),
        facts=facts,
        data_paths=data_paths,
        **rule,
    )


def load_symbol_mapping(path: Path) -> SymbolMapping:
    """Load symbol to asset class mappings from a YAML file.

    Args:
        path: Path to the symbol_mapping.yaml file.

    Returns:
        SymbolMapping object for looking up symbol exposures.
    """
    with open(path) as f:
        data = yaml.safe_load(f)

    default = _to_decimal_dict(data.pop("_default_stock", {"US": 1.0}))
    strict = data.pop("_strict", False)

    mappings = {
        symbol: _to_decimal_dict(exposure) for symbol, exposure in data.items()
    }

    return SymbolMapping(_mappings=mappings, _default=default, _strict=strict)
