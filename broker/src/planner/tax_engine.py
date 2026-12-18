"""The statutory US tax profile the rebalance planner validates before it plans."""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import Any

import yaml

from .facts import Facts, export_fx_cad_usd, load_brackets, active_export_pair, ordinary_income
from .tax import reject_moved_bracket_keys
from .constants import NIIT_RATE


@dataclass(frozen=True)
class TaxProfile:
    """Statutory US tax brackets, before foreign tax credits."""

    filing_status: str
    standard_deduction: float
    ordinary_brackets: list[tuple[float, float]]
    """[(threshold, marginal_rate), ...] sorted by threshold ascending."""

    capital_gains_brackets: list[tuple[float, float]]
    """[(threshold, marginal_rate), ...] sorted by threshold ascending."""

    expected_salary: float = 0.0

    niit_threshold: float = 0.0
    """MAGI threshold for the 3.8% Net Investment Income Tax (IRC §1411).
    $250K for MFJ, $200K for single. 0 = NIIT disabled."""

    niit_rate: float = float(NIIT_RATE)
    """NIIT rate (3.8% per IRC §1411)."""

    brackets_year: int | None = None
    """Statutory year of the standard deduction (merrillfront data/tax)."""


def load_tax_profile(path: Path, facts: Facts) -> TaxProfile:
    """Read statutory US tables and income from merrillfront; NIIT and
    filing status come from this app's tax profile."""
    raw: dict[str, Any] = yaml.safe_load(path.read_text()) or {}
    reject_moved_bracket_keys(raw, path)
    brackets = load_brackets(facts.tax_data_dir, raw["filing_status"])
    fx = export_fx_cad_usd(active_export_pair(facts)[0])
    household_usd, _ = ordinary_income(facts, fx)
    return TaxProfile(
        filing_status=raw["filing_status"],
        standard_deduction=float(brackets.us_standard_deduction),
        ordinary_brackets=[
            (float(t), float(r)) for t, r in brackets.us_ordinary
        ],
        capital_gains_brackets=[
            (float(t), float(r)) for t, r in brackets.us_ltcg
        ],
        expected_salary=float(household_usd),
        niit_threshold=float(raw.get("niit_threshold", 0)),
        niit_rate=float(raw.get("niit_rate", NIIT_RATE)),
        brackets_year=brackets.year,
    )
