from __future__ import annotations
"""YAML configuration loading for the IBKR portfolio planner.

This module provides functions to load three configuration files:
- config.yaml: Target allocations, tax rates, and general settings
- symbol_mapping.yaml: Symbol to asset class exposure mappings
- equivalents.yaml: Wash sale equivalent groups
"""

import math
from dataclasses import dataclass, fields
from datetime import date
from decimal import Decimal
from pathlib import Path
from typing import Any

from typing import TYPE_CHECKING
if TYPE_CHECKING:
    from .tax import PortfolioTaxProfile

import yaml

from .facts import Facts, FactsUnavailable, load_facts, active_export_pair


@dataclass(frozen=True)
class FutureCashNeed:
    """A known future cash need that may require selling portfolio positions."""

    name: str
    amount: Decimal
    target_date: date


@dataclass(frozen=True)
class TaxRates:
    """Federal tax rates for capital gains.

    Attributes:
        short_term: Tax rate for short-term capital gains (held one year or less).
        long_term: Tax rate for long-term capital gains (held more than one year).
    """

    short_term: Decimal
    long_term: Decimal


@dataclass(frozen=True)
class AssetCMA:
    """Capital market assumptions for one asset class."""
    mu: float     # expected annual return (nominal, geometric)
    sigma: float  # annualized volatility
    dist_yield: float = 0.0  # annual distribution yield (dividends/interest)
    qualified: bool = True  # True = qualified dividends (LTCG rate), False = ordinary income

@dataclass(frozen=True)
class CapitalMarketAssumptions:
    """Forward-looking return, volatility, and correlation assumptions.

    Loaded from config.yaml capital_market_assumptions section.
    The optimizer uses these assumptions for its return-aware drift penalty.

    Ref: Vanguard VCMM (2024), AQR CMA (2024), Dimson-Marsh-Staunton.
    See config.yaml for per-asset citations.
    """
    assets: dict[str, AssetCMA]
    correlations: dict[str, float]  # "US_Emerging": 0.68

    def portfolio_mu(self, weights: dict[str, float]) -> float:
        """Weighted average expected return."""
        return sum(weights.get(c, 0) * a.mu for c, a in self.assets.items())

    def active_risk(self, dev_weights: dict[str, float]) -> float:
        """Annualized tracking error of weight deviations: sqrt(devᵀ Σ dev).

        dev_weights maps asset class to (actual − target) portfolio weight.
        Classes missing from the CMA contribute nothing. This is the number
        the tax-aware literature reports for its calibrations: Moehle et al.
        (2021) run 0.2–0.5% active risk, Goldberg-Hand-Cai (2019) add
        0.1–0.6% incremental TE from harvesting.
        """
        total = 0.0
        for a, wa in dev_weights.items():
            a_i = self.assets.get(a)
            if not a_i:
                continue
            for b, wb in dev_weights.items():
                a_j = self.assets.get(b)
                if not a_j:
                    continue
                if a == b:
                    rho = 1.0
                else:
                    rho = self.correlations.get(
                        f"{a}_{b}", self.correlations.get(f"{b}_{a}", 0.0))
                total += wa * wb * rho * a_i.sigma * a_j.sigma
        return math.sqrt(max(0.0, total))


@dataclass(frozen=True)
class RebalanceRule:
    """The owner's settings for the rebalancing rule (`planner.rule`).

    Stock is a share of the household. Outside the triggers the household
    trades to the nearer destination. Beyond that, a holding above its company
    targets is sold only while each dollar of excess it removes carries at most
    `max_gain_per_excess` of gain or loss, at least `min_excess_share` of each
    dollar sold is excess, and the symbol's sale reaches `min_order_usd`.
    `trading_cost` is the allowance per dollar sold for spread and commission.
    Purchases are the benchmark fund and `bond_fund` only.
    """

    lower_trigger: Decimal
    lower_destination: Decimal
    upper_destination: Decimal
    upper_trigger: Decimal
    max_gain_per_excess: Decimal
    min_excess_share: Decimal
    trading_cost: Decimal
    min_order_usd: Decimal
    bond_fund: str

    @classmethod
    def read(cls, data):
        """Every value is the owner's: none has a default."""
        if data is None:
            return None
        names = [f.name for f in fields(cls)]
        if not isinstance(data, dict) or set(data) != set(names):
            raise ValueError('config.yaml `rule:` must state exactly: ' + ', '.join(names))
        return cls(**{name: str(data[name]) if name == 'bond_fund' else Decimal(str(data[name]))
                      for name in names})


@dataclass(frozen=True)
class Config:
    """Main configuration for the portfolio planner.

    Attributes:
        allocations: Named target allocations, each mapping asset classes to weights.
        default_allocation: Name of the default allocation to use.
        eligible_funds: List of fund symbols eligible for purchase.
        tolerance: Rebalancing tolerance threshold.
        expense_ratios: Fund expense ratios by symbol.
        tax_rates: Short-term and long-term tax rates.
        max_data_staleness_days: Maximum age of portfolio data in days.
        wash_sale_window_days: Wash sale window in days (typically 31).
        facts: Where the shared facts were read from (merrillfront's plan),
            or None for a config with no ``facts:`` block (test fixtures).
        data_paths: The NEWEST export pair at load time, derived from
            ``facts`` — never configured directly. The web layer re-resolves
            the pair on every poll; CLI runs are one-shot so this is enough.
    """

    allocations: dict[str, dict[str, Decimal]]
    default_allocation: str | None
    eligible_funds: list[str]
    tolerance: Decimal
    expense_ratios: dict[str, Decimal]
    tax_rates: TaxRates
    max_data_staleness_days: int
    wash_sale_window_days: int
    buy_limit_buffer: Decimal
    commission_per_share: Decimal
    min_commission: Decimal
    estimated_spread_pct: Decimal
    min_cash_reserve: Decimal = Decimal("0")
    simplification_value_per_symbol: Decimal = Decimal("0")
    # Owner-stated one-time dollar value of holding one fewer position (USD).
    # Unlike the retired uncalibrated bonus, this is the owner's own preference;
    # the objective credits it per stock symbol fully exited and charges it per
    # ticker newly opened.
    position_hassle_usd: Decimal = Decimal("0")
    expected_holding_years: int = 10
    loss_carryforward_st: Decimal = Decimal("0")
    loss_carryforward_lt: Decimal = Decimal("0")
    # Filing year the US carryforward numbers came from — surfaced in the
    # UI so a stale entry is visible instead of silently trusted.
    loss_carryforward_as_of_year: int | None = None
    canada_net_capital_loss_cad: Decimal = Decimal("0")
    canada_loss_bank_as_of_year: int | None = None
    future_cash_needs: tuple[FutureCashNeed, ...] = ()
    expected_cash_inflows: tuple[FutureCashNeed, ...] = ()
    # The bond target binds from below: the sleeve is a standing liquidity
    # reserve (layoff runway), so the optimizer may trim overweight down to
    # target but never plan bonds below it. Deviation pricing alone can't
    # protect it — short-Treasury vol is so low that the drift penalty
    # charges ~nothing to zero the class.
    bond_target_is_floor: bool = False
    comfort_zone: list[str] | None = None
    facts: Facts | None = None
    data_paths: dict[str, str] | None = None
    # Cash-flow-aware rebalancing: how many months ahead to look when
    # computing the bond reserve from future cash needs. See
    # the cashflow review in the Rust rebalance crate.
    cashflow_reserve_horizon_months: int = 12
    cma: CapitalMarketAssumptions | None = None
    # Drift penalty preferences (optimizer/objective.py). The penalty is the
    # certainty-equivalent cost of carrying active risk:
    #   (risk_aversion / 2) · devᵀ Σ dev / V · drift_duration_years
    # risk_aversion is relative risk aversion (CRRA γ): Dammon-Spatt-Zhang
    # (2001) use 3; log utility is 1. drift_duration_years is how long a
    # deviation persists before flows/harvests correct it — the horizon the
    # one-shot tax cost is weighed against.
    risk_aversion: float = 3.0
    drift_duration_years: float = 3.0
    # Whether embedded gains escape tax at death (US step-up). False for
    # residents of jurisdictions with deemed disposition at death (e.g.
    # Canada): the tax is paid eventually regardless, so realizing a gain
    # now costs only the time value of the tax, and the optimizer credits
    # realizations with the PV of the extinguished future liability.
    step_up_at_death: bool = True
    # Global market-cap equity weights (VT). Single source of truth —
    # used by simulation and asset location. Keys must match CMA asset names.
    equity_weights: dict[str, float] | None = None
    # Explicit frozen VT policy; absent preserves existing optimizer behavior.
    composition_policy_path: Path | None = None
    # Optional allowlist for harvest replacements outside eligible_funds.
    allowed_swap_funds: tuple[str, ...] | None = None
    # The rebalancing rule's settings; absent, no basket can be proposed.
    rule: RebalanceRule | None = None


@dataclass
class SymbolMapping:
    """Mapping from symbols to asset class exposures.

    Attributes:
        _mappings: Symbol to exposure dict mapping.
        _default: Default exposure for unknown symbols.
        _strict: If True, raise KeyError for unknown symbols.

    Properties:
        symbols: Set of all explicitly mapped symbols.

    Supports `in` operator: `if "VTI" in mapping: ...`
    """

    _mappings: dict[str, dict[str, Decimal]]
    _default: dict[str, Decimal]
    _strict: bool

    @property
    def symbols(self) -> set[str]:
        """Set of all explicitly mapped symbols."""
        return set(self._mappings.keys())

    def __contains__(self, symbol: str) -> bool:
        """Enable `if symbol in mapping` syntax."""
        return symbol in self._mappings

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


@dataclass
class Equivalents:
    """Wash sale equivalent pairs.

    Tracks which symbols are considered "substantially identical" for
    wash sale purposes. Pairs are bidirectional: if VTI→ITOT then ITOT→VTI.

    Attributes:
        _pairs: Bidirectional dict mapping each symbol to its swap target.
    """

    _pairs: dict[str, str]

    def are_equivalent(self, symbol_a: str, symbol_b: str) -> bool:
        """Check if two symbols are an equivalent pair.

        Args:
            symbol_a: First symbol.
            symbol_b: Second symbol.

        Returns:
            True if the symbols are a swap pair.
        """
        return self._pairs.get(symbol_a) == symbol_b

    def get_equivalents(self, symbol: str) -> set[str]:
        """Get all symbols equivalent to the given symbol.

        Args:
            symbol: The symbol to find equivalents for.

        Returns:
            Set of equivalent symbols (0 or 1 elements).
        """
        target = self._pairs.get(symbol)
        if target is not None:
            return {target}
        return set()

    def get_swap_target(self, symbol: str) -> str | None:
        """Get the swap target for a symbol.

        Args:
            symbol: The symbol to find a swap target for.

        Returns:
            The swap target symbol, or None if no equivalent exists.
        """
        return self._pairs.get(symbol)

    @property
    def all_symbols(self) -> set[str]:
        """All symbols that are part of an equivalent pair."""
        return set(self._pairs.keys())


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

    allocations = {
        name: _to_decimal_dict(alloc)
        for name, alloc in (data.get("allocations") or {}).items()
    }

    if "tax_rates" not in data:
        raise ValueError("config.yaml missing required 'tax_rates' section")

    default_alloc = data.get("default_allocation")
    if default_alloc and default_alloc not in allocations and default_alloc != "merton":
        raise ValueError(
            f"default_allocation '{default_alloc}' not found in allocations "
            f"(available: {list(allocations.keys()) + ['merton']})"
        )

    eligible = data.get("eligible_funds", [])
    if not eligible:
        raise ValueError("config.yaml must specify at least one eligible_fund")

    if _dec(data.get("simplification_value_per_symbol"), 0) != 0:
        raise ValueError("simplification_value_per_symbol is retired; remove it or set it to zero")

    swap_funds = data.get("allowed_swap_funds")
    if swap_funds is not None and (not isinstance(swap_funds, list) or
            any(not isinstance(symbol, str) or not symbol.strip() for symbol in swap_funds)):
        raise ValueError("allowed_swap_funds must be a list of symbols")

    ibkr = data.get("ibkr", {})

    # The observed facts moved to merrillfront's household.yaml on 2026-09-01
    # (src/planner/facts.py). A lingering copy here would be exactly the
    # silent drift that move was for, so the old keys are an error, not a
    # fallback.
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

    cma_raw = data.get("capital_market_assumptions")
    cma = None
    if cma_raw:
        cma_assets = {}
        cma_corr = cma_raw.get("correlations", {})
        for cls, vals in cma_raw.items():
            if cls == "correlations":
                continue
            cma_assets[cls] = AssetCMA(
                mu=float(vals["mu"]),
                sigma=float(vals["sigma"]),
                dist_yield=float(vals.get("dist_yield", 0.0)),
                qualified=bool(vals.get("qualified", True)),
            )
        cma = CapitalMarketAssumptions(assets=cma_assets, correlations=cma_corr)

    return Config(
        allocations=allocations,
        default_allocation=default_alloc,
        eligible_funds=eligible,
        allowed_swap_funds=None if swap_funds is None else tuple(swap_funds),
        tolerance=_dec(data.get("tolerance"), 0.01),
        expense_ratios=_to_decimal_dict(data.get("expense_ratios", {})),
        tax_rates=TaxRates(
            short_term=_dec(data["tax_rates"]["short_term"]),
            long_term=_dec(data["tax_rates"]["long_term"]),
        ),
        max_data_staleness_days=data.get("max_data_staleness_days", 2),
        wash_sale_window_days=data.get("wash_sale_window_days", 31),
        buy_limit_buffer=_dec(ibkr.get("buy_limit_buffer"), 0.03),
        commission_per_share=_dec(ibkr.get("commission_per_share"), 0.0035),
        min_commission=_dec(ibkr.get("min_commission"), 0.35),
        estimated_spread_pct=_dec(ibkr.get("estimated_spread_pct"), 0.0001),
        min_cash_reserve=_dec(data.get("min_cash_reserve"), 0),
        simplification_value_per_symbol=Decimal("0"),
        loss_carryforward_st=facts.us_carryforward_st if facts else Decimal("0"),
        loss_carryforward_lt=facts.us_carryforward_lt if facts else Decimal("0"),
        loss_carryforward_as_of_year=facts.us_carryforward_as_of_year if facts else None,
        canada_loss_bank_as_of_year=facts.ca_loss_bank_as_of_year if facts else None,
        canada_net_capital_loss_cad=(
            facts.ca_net_capital_loss_cad if facts else Decimal("0")),
        future_cash_needs=tuple(
            FutureCashNeed(
                name=e["name"],
                amount=_dec(e["amount"]),
                target_date=date.fromisoformat(str(e["date"])),
            )
            for e in data.get("future_cash_needs", [])
        ),
        expected_cash_inflows=tuple(
            FutureCashNeed(
                name=e["name"],
                amount=_dec(e["amount"]),
                target_date=date.fromisoformat(str(e["date"])),
            )
            for e in data.get("expected_cash_inflows", [])
        ),
        bond_target_is_floor=bool(data.get("bond_target_is_floor", False)),
        comfort_zone=data.get("comfort_zone"),
        facts=facts,
        data_paths=data_paths,
        cashflow_reserve_horizon_months=data.get("cashflow_reserve_horizon_months", 12),
        cma=cma,
        risk_aversion=float(data.get("risk_aversion", 3.0)),
        drift_duration_years=float(data.get("drift_duration_years", 3.0)),
        step_up_at_death=bool(data.get("step_up_at_death", True)),
        expected_holding_years=int(data.get("expected_holding_years", 10)),
        position_hassle_usd=_dec(data.get("position_hassle_usd"), 0),
        equity_weights={k: float(v) for k, v in data["equity_weights"].items()} if data.get("equity_weights") else None,
        composition_policy_path=(path.parent / data['composition_policy']).resolve() if data.get('composition_policy') else None,
        rule=RebalanceRule.read(data.get('rule')),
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


def load_equivalents(path: Path) -> Equivalents:
    """Load wash sale equivalent pairs from a YAML file.

    The YAML dict maps primary → swap target. This function builds
    bidirectional pairs (A→B and B→A).

    Args:
        path: Path to the equivalents.yaml file.

    Returns:
        Equivalents object for checking symbol equivalence.
    """
    with open(path) as f:
        data = yaml.safe_load(f)

    raw = data.get("equivalents") or {}
    pairs: dict[str, str] = {}
    for primary, target in raw.items():
        pairs[primary] = target
        pairs[target] = primary
    return Equivalents(_pairs=pairs)


from .tax import load_tax_profile as _load_tax_profile


@dataclass(frozen=True)
class ConfigBundle:
    """All configuration files bundled together.

    Attributes:
        config: Main planner config (allocations, tax rates, thresholds).
        mapping: Symbol to asset class exposure mappings.
        equivalents: Wash sale equivalent pairs.
        tax_profile: Tax bracket and filing status data.
    """

    config: Config
    mapping: SymbolMapping
    equivalents: Equivalents
    tax_profile: "PortfolioTaxProfile"


def load_all(config_dir: Path) -> ConfigBundle:
    """Load all configuration files from a directory.

    Args:
        config_dir: Path to directory containing config.yaml,
            symbol_mapping.yaml, equivalents.yaml, and tax_profile.yaml.

    Returns:
        ConfigBundle with the four config objects.
    """
    config = load_config(config_dir / "config.yaml")
    if config.facts is None:
        raise FactsUnavailable(
            f"{config_dir / 'config.yaml'}: no `facts:` block — the tax brackets "
            "are read from merrillfront's data/tax/ through it, so a bundle "
            "cannot be built without one")
    return ConfigBundle(
        config=config,
        mapping=load_symbol_mapping(config_dir / "symbol_mapping.yaml"),
        equivalents=load_equivalents(config_dir / "equivalents.yaml"),
        tax_profile=_load_tax_profile(config_dir / "tax_profile.yaml", config.facts),
    )
