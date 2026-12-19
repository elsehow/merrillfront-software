"""Tax computation with marginal bracket awareness.

Loads a tax profile (income, brackets, filing status) and computes
marginal and effective rates for capital gains and dividends.
"""

from dataclasses import dataclass
from decimal import Decimal
from pathlib import Path

import yaml

from .constants import NIIT_RATE
from .facts import (
    Brackets, Facts, export_fx_cad_usd, load_brackets,
    active_export_pair, ordinary_income, ordinary_incomes,
)


@dataclass(frozen=True)
class EngineMember:
    """One person as the proved tax engine reads them: born on January 1 of
    ``birth_year``, as a plan's member is, with their declared ordinary
    incomes, each ``(engine facet, usd, cad)``."""

    birth_year: int
    incomes: tuple[tuple[str, Decimal, Decimal], ...] = ()


@dataclass(frozen=True)
class PortfolioTaxProfile:
    """Tax profile for the IBKR portfolio's capital-gains/dividend
    calculations and joint optimizer accounting."""

    filing_status: str
    expected_salary: Decimal
    standard_deduction: Decimal
    qualified_dividends: bool
    # Canadian (filed separately — the account owner's income only)
    canada_salary: Decimal
    # Net Investment Income Tax (IRC 1411) — 3.8% on the lesser of net
    # investment income or MAGI above the threshold. 0 disables it.
    niit_threshold: Decimal = Decimal("0")
    niit_rate: Decimal = NIIT_RATE
    # IRC 877A(a)(3) exclusion: the slice of a covered expatriate's net
    # mark-to-market gain that escapes the exit tax. Indexed annually.
    us_877a_exclusion: Decimal = Decimal("0")
    us_877a_exclusion_year: int | None = None
    brackets_year: int | None = None
    """The statutory year of the tables (merrillfront data/tax)."""
    canada_salary_cad: Decimal | None = None
    """The owner's CAD income for the search model. Assessed returns use
    the per-member CAD amounts in members."""
    members: tuple[EngineMember, ...] = ()
    """The account's owner, then on a joint return their spouse (the other of
    the plan's first two members), as the tax engine reads them."""


_MOVED_TO_MERRILLFRONT = (
    "expected_salary",
    "canada_salary",
    "standard_deduction",
    "us_ordinary_brackets",
    "us_lt_cap_gains_brackets",
    "canada_federal_brackets",
    "canada_bc_brackets",
    "canada_basic_personal_amount",
    "canada_bc_basic_personal_amount",
)


def reject_moved_bracket_keys(data: dict, path: Path) -> None:
    """The statutory tables and the expected incomes left tax_profile.yaml
    on 2026-09-02; a reappearing key would be a second, drifting copy."""
    for key in _MOVED_TO_MERRILLFRONT:
        if key in data:
            where = ("config/household.yaml `income:`"
                     if key in ("expected_salary", "canada_salary")
                     else "data/tax/")
            raise ValueError(
                f"{path.name}: `{key}` moved to merrillfront's {where} "
                "(read via config.yaml's `facts:` block) — remove it")


def require_filing_status(path: Path) -> None:
    """The optimizer reads the filing status from the file itself, so the
    file must state it; the loader's default of ``single`` does not count."""
    if "filing_status" not in (yaml.safe_load(path.read_text()) or {}):
        raise KeyError("filing_status")


def load_tax_profile(path: Path, facts: Facts) -> PortfolioTaxProfile:
    """Load the profile: this tool's inputs from ``path`` (tax_profile.yaml);
    the statutory tables, the expected incomes and the FX they convert at
    from merrillfront through ``facts``."""
    with open(path) as f:
        data = yaml.safe_load(f) or {}
    reject_moved_bracket_keys(data, path)
    filing_status = data.get("filing_status", "single")
    b: Brackets = load_brackets(facts.tax_data_dir, filing_status)
    fx = export_fx_cad_usd(active_export_pair(facts)[0])
    household_usd, _ = ordinary_income(facts, fx)
    owner_usd, owner_cad = ordinary_income(facts, fx, member=facts.owner)
    born = dict(facts.birth_years)
    spouses = [m for m in facts.members[:2] if m != facts.owner] if facts.owner in facts.members[:2] else []
    people = [facts.owner] + (spouses[:1] if filing_status == "married_filing_jointly" else [])
    members = tuple(EngineMember(born[m], ordinary_incomes(facts, fx, member=m))
                    for m in people if m in born)

    return PortfolioTaxProfile(
        filing_status=filing_status,
        expected_salary=household_usd,
        standard_deduction=b.us_standard_deduction,
        qualified_dividends=data.get("qualified_dividends", True),
        canada_salary=owner_usd,
        niit_threshold=Decimal(str(data.get("niit_threshold", 0))),
        niit_rate=Decimal(str(data.get("niit_rate", NIIT_RATE))),
        us_877a_exclusion=Decimal(str(data.get("us_877a_exclusion", 0))),
        us_877a_exclusion_year=data.get("us_877a_exclusion_year"),
        brackets_year=b.year,
        canada_salary_cad=owner_cad,
        members=members,
    )

