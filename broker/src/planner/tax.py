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
    Brackets, Facts, Threshold, export_fx_cad_usd, load_brackets,
    active_export_pair, ordinary_income, ordinary_incomes,
)


@dataclass(frozen=True)
class TaxBracket:
    """A single tax bracket: [floor, ceiling, rate]."""

    floor: Decimal
    ceiling: Decimal | None  # None = no limit
    rate: Decimal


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
    calculations and joint optimizer accounting. tax_engine.TaxProfile
    exposes marginal US rates from the same statutory source."""

    filing_status: str
    expected_salary: Decimal
    standard_deduction: Decimal
    ordinary_brackets: tuple[TaxBracket, ...]
    lt_cap_gains_brackets: tuple[TaxBracket, ...]
    qualified_dividends: bool
    # Canadian (filed separately — the account owner's income only)
    canada_salary: Decimal
    canada_federal_brackets: tuple[TaxBracket, ...]
    canada_bc_brackets: tuple[TaxBracket, ...]
    canada_basic_personal: Decimal
    """The federal BPA at its maximum (ITA §118(1.1)(a))."""
    canada_bc_basic_personal: Decimal
    # Net Investment Income Tax (IRC 1411) — 3.8% on the lesser of net
    # investment income or MAGI above the threshold. 0 disables it.
    niit_threshold: Decimal = Decimal("0")
    niit_rate: Decimal = NIIT_RATE
    # IRC 877A(a)(3) exclusion: the slice of a covered expatriate's net
    # mark-to-market gain that escapes the exit tax. Indexed annually.
    us_877a_exclusion: Decimal = Decimal("0")
    us_877a_exclusion_year: int | None = None
    # Federal BPA phaseout (ITA §118(1.1)(b)): the amount falls linearly
    # from canada_basic_personal at phaseout_start to canada_basic_personal_min
    # at phaseout_end. None = flat (fixture profiles).
    canada_basic_personal_min: Decimal | None = None
    canada_bpa_phaseout_start: Decimal | None = None
    canada_bpa_phaseout_end: Decimal | None = None
    brackets_year: int | None = None
    """The statutory year the tables above are for (merrillfront data/tax)."""
    canada_salary_cad: Decimal | None = None
    """The owner's CAD income for the search model. Assessed returns use
    the per-member CAD amounts in members."""
    income_fx_cad_usd: Decimal | None = None
    """The CAD→USD rate the incomes were converted at (the export's own)."""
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


def brackets_from_thresholds(rows: tuple[Threshold, ...]) -> tuple[TaxBracket, ...]:
    """merrillfront's (threshold, rate) rows → this module's [floor, ceiling, rate]."""
    out = []
    for i, (floor, rate) in enumerate(rows):
        ceiling = rows[i + 1][0] if i + 1 < len(rows) else None
        out.append(TaxBracket(floor=floor, ceiling=ceiling, rate=rate))
    return tuple(out)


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
        ordinary_brackets=brackets_from_thresholds(b.us_ordinary),
        lt_cap_gains_brackets=brackets_from_thresholds(b.us_ltcg),
        qualified_dividends=data.get("qualified_dividends", True),
        canada_salary=owner_usd,
        canada_federal_brackets=brackets_from_thresholds(b.ca_federal),
        canada_bc_brackets=brackets_from_thresholds(b.bc),
        canada_basic_personal=b.ca_bpa_max,
        canada_bc_basic_personal=b.bc_bpa,
        niit_threshold=Decimal(str(data.get("niit_threshold", 0))),
        niit_rate=Decimal(str(data.get("niit_rate", NIIT_RATE))),
        us_877a_exclusion=Decimal(str(data.get("us_877a_exclusion", 0))),
        us_877a_exclusion_year=data.get("us_877a_exclusion_year"),
        canada_basic_personal_min=b.ca_bpa_min,
        canada_bpa_phaseout_start=b.ca_bpa_phaseout_start,
        canada_bpa_phaseout_end=b.ca_bpa_phaseout_end,
        brackets_year=b.year,
        canada_salary_cad=owner_cad,
        income_fx_cad_usd=fx,
        members=members,
    )

