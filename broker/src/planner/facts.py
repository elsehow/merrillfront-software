"""Read explicitly selected household facts through the shared contract.

The selected plan binds the account owner, Flex report read models, Canadian
loss banks, US capital-loss carryovers and income streams. Merrillfront owns
parsing, reconciliation and activation; activity hashes bind generated CSVs to
their original report. The shared installed tax tables provide statutory rates.
Income conversion uses the selected report's CAD/USD observation.

Missing facts fail explicitly rather than falling back to a stale local copy.
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from datetime import date
from decimal import Decimal
from pathlib import Path

import yaml

from . import clock
from .constants import CAN_INCLUSION_RATE


class FactsUnavailable(ValueError):
    """The plan, the account, or the exports cannot be found. Always loud:
    a silent fallback to zero or to a stale copy is the failure this module
    exists to prevent."""


@dataclass(frozen=True)
class IncomeStream:
    """One ``income:`` entry of the plan, as declared (no growth applied)."""

    name: str
    member: str | None
    amount_per_yr: Decimal
    currency: str
    """``usd`` or ``cad`` (merrillfront's ``CurrencyYaml``; absent = usd)."""
    tax_character: str | None
    start_year: int | None
    end_year: int

    def active_in(self, year: int) -> bool:
        return (self.start_year is None or self.start_year <= year) and self.end_year >= year


@dataclass(frozen=True)
class Facts:
    plan_path: Path
    account: str
    owner: str
    exports_dir: Path
    notices_dir: Path
    tax_data_dir: Path
    """merrillfront's ``data/tax/`` — the bracket tables, see :func:`load_brackets`."""
    ca_net_capital_loss_cad: Decimal
    us_carryforward_st: Decimal
    us_carryforward_lt: Decimal
    us_carryforward_as_of_year: int | None
    members: tuple[str, ...] = ()
    incomes: tuple[IncomeStream, ...] = ()
    birth_years: tuple[tuple[str, int], ...] = ()
    """Each member's ``birth_year``, as the plan declares it; the tax engine
    reads each person's age (a plan's member is born on January 1)."""
    ca_loss_bank_as_of_year: int | None = None
    pinned_positions: Path | None = None


_POSITIONS = re.compile(r"^(\d{4}-\d{2}-\d{2})\.positions\.csv$")


def load_facts(plan_path: Path, account: str) -> Facts:
    """Read the four contract keys for ``account`` out of ``plan_path``."""
    if not plan_path.exists():
        raise FactsUnavailable(
            f"household plan not found: {plan_path}. `facts.household_plan` in "
            "config.yaml must name the selected private plan.")
    plan = yaml.safe_load(plan_path.read_text()) or {}
    accounts = plan.get("accounts") or []
    acct = next((a for a in accounts if a.get("name") == account), None)
    if acct is None:
        names = [a.get("name") for a in accounts]
        raise FactsUnavailable(
            f"{plan_path}: no account named {account!r} (have {names})")
    lots_file = acct.get("lots_file")
    if not lots_file:
        raise FactsUnavailable(
            f"{plan_path}: account {account!r} has no lots_file — it must point "
            "at a dated IBKR positions export")
    owner = acct.get("owner")
    if not owner:
        raise FactsUnavailable(f"{plan_path}: account {account!r} has no owner")
    exports_dir = (plan_path.parent / lots_file).parent

    banks = plan.get("ca_net_capital_loss_carryforward") or {}
    if owner not in banks:
        raise FactsUnavailable(
            f"{plan_path}: ca_net_capital_loss_carryforward has no entry for "
            f"{owner!r} — state it explicitly (0.00 if none); this tool will "
            "not assume a bank")
    us = plan.get("us_capital_loss_carryover") or {}
    as_of = us.get("as_of_year")
    from .runtime import resources
    tax_data_dir = resources() / "data" / "tax"
    if not tax_data_dir.is_dir():
        raise FactsUnavailable('Installed Merrillfront resources lack data/tax')
    members = tuple(m.get("name") for m in (plan.get("members") or []) if m.get("name"))
    if owner not in members:
        raise FactsUnavailable(
            f"{plan_path}: account {account!r} owner {owner!r} is not a member "
            f"(have {list(members)})")
    notice_path = plan_path.parent / "cra_notices" / "notices.yaml"
    covered_year = None
    if notice_path.exists():
        notice_data = yaml.safe_load(notice_path.read_text()) or {}
        if notice_data.get("member") == owner and notice_data.get("basis") == "allowable":
            matches = [int(n["tax_year"]) for n in notice_data.get("notices", [])
                       if n.get("unused_balance_cad") is not None
                       and Decimal(str(n["unused_balance_cad"])) == Decimal(str(banks[owner]))]
            covered_year = max(matches) if matches else None
    return Facts(
        plan_path=plan_path,
        account=account,
        owner=owner,
        exports_dir=exports_dir,
        notices_dir=plan_path.parent / "cra_notices",
        tax_data_dir=tax_data_dir,
        ca_net_capital_loss_cad=Decimal(str(banks[owner])),
        us_carryforward_st=Decimal(str(us.get("short_term", 0) or 0)),
        us_carryforward_lt=Decimal(str(us.get("long_term", 0) or 0)),
        us_carryforward_as_of_year=int(as_of) if as_of is not None else None,
        members=members,
        incomes=_income_streams(plan, plan_path),
        birth_years=tuple((m["name"], int(m["birth_year"])) for m in (plan.get("members") or [])
                          if m.get("name") and m.get("birth_year") is not None),
        ca_loss_bank_as_of_year=covered_year,
        pinned_positions=(plan_path.parent / lots_file).resolve(),
    )


def _income_streams(plan: dict, plan_path: Path) -> tuple[IncomeStream, ...]:
    out = []
    for raw in plan.get("income") or []:
        try:
            out.append(IncomeStream(
                name=str(raw["name"]),
                member=raw.get("member"),
                amount_per_yr=Decimal(str(raw["amount_per_yr"])),
                currency=str(raw.get("currency") or "usd").lower(),
                tax_character=raw.get("tax_character"),
                start_year=int(raw["start_year"]) if raw.get("start_year") is not None else None,
                end_year=int(raw["end_year"]),
            ))
        except (KeyError, TypeError, ValueError) as e:
            raise FactsUnavailable(
                f"{plan_path}: income entry {raw.get('name')!r} is malformed ({e})") from e
        if out[-1].currency not in ("usd", "cad"):
            raise FactsUnavailable(
                f"{plan_path}: income {out[-1].name!r} currency {out[-1].currency!r} "
                "is neither usd nor cad")
    return tuple(out)


# Plan tax characters that are ORDINARY, NON-INVESTMENT income on the US
# return — what tax_profile.yaml's `expected_salary` meant. Investment
# characters (dividends, gains, interest) are what this tool computes from
# the book itself; tax-free and return-of-capital streams are not income.
# The set is closed on purpose: a character outside either set is a plan
# change this tool has not classified, and it stops rather than guesses.
US_ORDINARY_CHARACTERS = frozenset({
    "employment_salary", "self_employment_net", "ucrp_pension",
    "plan457b_distribution", "rrsp_distribution",
})
NON_INCOME_CHARACTERS = frozenset({
    "tax_free", "roth_ira_distribution", "roc_distribution", "tfsa_growth",
    "charitable_in_kind",
    "ordinary_interest", "qualified_dividend_us", "eligible_dividend_canadian",
    "non_eligible_dividend_ca", "foreign_dividend_withheld", "ltcg", "stcg",
    "oid_accrual",
})


# Each ordinary character as the tax engine names the facet it is
# (`cashflow::TaxFacet`). A name, not a rule: the engine reads each facet.
ENGINE_FACETS = {
    "employment_salary": "EmploymentSalary", "self_employment_net": "SelfEmploymentNet",
    "ucrp_pension": "UcrpPension", "plan457b_distribution": "Plan457bDistribution",
    "rrsp_distribution": "RrspDistribution",
}


def ordinary_income(
    facts: Facts, cad_usd: Decimal, year: int | None = None,
    member: str | None = None,
) -> tuple[Decimal, Decimal]:
    """This year's declared ordinary income as ``(usd, cad)``: all members'
    (the MFJ return) or one ``member``'s (the CA return). CAD streams
    convert at ``cad_usd``; USD streams back at its inverse."""
    usd = cad = Decimal("0")
    for _, u, c in ordinary_incomes(facts, cad_usd, year, member):
        usd += u
        cad += c
    return usd, cad


def ordinary_incomes(
    facts: Facts, cad_usd: Decimal, year: int | None = None,
    member: str | None = None,
) -> tuple[tuple[str, Decimal, Decimal], ...]:
    """This year's declared ordinary incomes, each ``(engine facet, usd,
    cad)``, of all members or of one ``member``."""
    year = year or clock.today().year
    out = []
    for inc in facts.incomes:
        if not inc.active_in(year):
            continue
        if member is not None and inc.member != member:
            continue
        ch = inc.tax_character or "employment_salary"
        if ch in NON_INCOME_CHARACTERS:
            continue
        if ch not in US_ORDINARY_CHARACTERS:
            raise FactsUnavailable(
                f"{facts.plan_path}: income {inc.name!r} has tax_character "
                f"{ch!r}, which this tool has not classified as ordinary income "
                "or not — add it to facts.US_ORDINARY_CHARACTERS or "
                "NON_INCOME_CHARACTERS")
        if inc.currency == "cad":
            out.append((ENGINE_FACETS[ch], inc.amount_per_yr * cad_usd, inc.amount_per_yr))
        else:
            out.append((ENGINE_FACETS[ch], inc.amount_per_yr, inc.amount_per_yr / cad_usd))
    return tuple(out)


_FX_HEADER = ["Date/Time", "FromCurrency", "ToCurrency", "Rate"]


def export_fx_cad_usd(positions_path: Path) -> Decimal:
    """The ``CAD→USD`` rate in a positions export's FX block: the report-date
    rate IBKR itself used, and the rate merrillfront's plan converts CAD
    balances at. Loud when the block or the row is missing."""
    import csv
    rows = list(csv.reader(positions_path.open(newline="")))
    try:
        i = rows.index(_FX_HEADER)
    except ValueError:
        raise FactsUnavailable(
            f"{positions_path.name}: no FX block (add the 'FX Rates' section "
            "to the Flex query)") from None
    for r in rows[i + 1:]:
        if len(r) >= 4 and r[1] == "CAD" and r[2] == "USD":
            rate = Decimal(r[3])
            if not (Decimal("0.5") < rate < Decimal("1.1")):
                raise FactsUnavailable(
                    f"{positions_path.name}: CAD→USD {rate} is not a plausible rate")
            return rate
    raise FactsUnavailable(f"{positions_path.name}: FX block has no CAD→USD row")


def active_export_pair(facts: Facts) -> tuple[Path, Path]:
    """Both applications follow the plan pin; unrelated newer files cannot win.

    The optional fallback supports legacy in-memory Facts fixtures. Filesystem
    configurations always set pinned_positions via load_facts.
    """
    if facts.pinned_positions is None:
        return newest_export_pair(facts.exports_dir)
    # Read again so an atomic import is visible before configuration reload.
    plan = yaml.safe_load(facts.plan_path.read_text())
    account = next(a for a in plan['accounts'] if a['name'] == facts.account)
    positions = (facts.plan_path.parent / account['lots_file']).resolve()
    if not positions.is_relative_to(facts.plan_path.parent.resolve()):
        raise FactsUnavailable('Selected broker input must stay inside the shared plan directory')
    realized = positions.with_name(positions.name.replace('.positions.csv', '.realized_ytd.csv'))
    if not positions.exists() or not realized.exists() or positions == realized:
        raise FactsUnavailable('Selected positions/realized_ytd derivatives are missing; import Household_Snapshot.xml in merrillfront')
    return positions, realized


def newest_export_pair(exports_dir: Path) -> tuple[Path, Path]:
    """The lexically newest ``<date>.positions.csv`` and its
    ``<date>.realized_ytd.csv`` sibling. Cheap enough to call on every poll,
    so a freshly dropped export is used without a restart."""
    if not exports_dir.is_dir():
        raise FactsUnavailable(f"exports directory not found: {exports_dir}")
    dated = sorted(p for p in exports_dir.iterdir() if _POSITIONS.match(p.name))
    if not dated:
        raise FactsUnavailable(
            f"{exports_dir}: no dated exports (want YYYY-MM-DD.positions.csv)")
    positions = dated[-1]
    realized = positions.with_name(
        positions.name.replace(".positions.csv", ".realized_ytd.csv"))
    if not realized.exists():
        raise FactsUnavailable(
            f"{positions.name} has no {realized.name} sibling — export both "
            "Flex queries for the same report date")
    return positions, realized


# ---------------------------------------------------------------------------
# Statutory brackets — merrillfront data/tax/{us,ca,bc}/brackets_<year>.yaml
# ---------------------------------------------------------------------------

Threshold = tuple[Decimal, Decimal]
"""``(threshold, marginal_rate)``: the rate that applies FROM ``threshold`` up."""


@dataclass(frozen=True)
class Brackets:
    """One tax year's statutory tables, as merrillfront vendors them.

    Thresholds are nominal for ``year``: USD for the US tables, CAD for the
    federal and BC ones. The CA basic personal amount is the two-tier
    ITA §118(1.1) form (full below ``phaseout_start``, minimum above
    ``phaseout_end``, linear between).
    """

    year: int
    filing_status: str
    """This tool's token (``married_filing_jointly`` / ``single``); the US
    file was chosen to match it."""
    us_standard_deduction: Decimal
    us_ordinary: tuple[Threshold, ...]
    us_ltcg: tuple[Threshold, ...]
    ca_federal: tuple[Threshold, ...]
    ca_bpa_max: Decimal
    ca_bpa_min: Decimal
    ca_bpa_phaseout_start: Decimal
    ca_bpa_phaseout_end: Decimal
    ca_inclusion_rate: Decimal
    bc: tuple[Threshold, ...]
    bc_bpa: Decimal
    sources: tuple[Path, Path, Path]
    """The us, ca, bc files read, in that order."""


_BRACKET_FILE = re.compile(r"^brackets_(\d{4})\.yaml$")
# This tool's filing-status token → merrillfront's file stem and its
# `filing_status:` field. merrillfront keeps one file per status.
_US_FILES = {
    "married_filing_jointly": ("brackets_{year}.yaml", "mfj"),
    "single": ("brackets_single_{year}.yaml", "single"),
}


def available_bracket_years(tax_data_dir: Path) -> list[int]:
    """Years merrillfront carries a US schedule for, ascending."""
    us_dir = tax_data_dir / "us"
    if not us_dir.is_dir():
        raise FactsUnavailable(f"{us_dir}: not a directory")
    years = []
    for p in us_dir.iterdir():
        m = _BRACKET_FILE.match(p.name)
        if m:
            years.append(int(m.group(1)))
    return sorted(years)


def load_brackets(
    tax_data_dir: Path, filing_status: str, today: date | None = None,
) -> Brackets:
    """The newest bracket year at or before ``today``, all three jurisdictions.

    merrillfront compiles one year in (``include_str!``); this tool picks by
    the clock so that adding ``brackets_2027.yaml`` over there rolls this
    tool over on Jan 1 with no edit here. A year present for one
    jurisdiction but not all three is an error, not a mix.
    """
    today = today or clock.today()
    if not tax_data_dir.is_dir():
        raise FactsUnavailable(f"{tax_data_dir}: not a directory")
    if filing_status not in _US_FILES:
        raise FactsUnavailable(
            f"filing_status {filing_status!r}: no merrillfront bracket file for "
            f"it (have {sorted(_US_FILES)})")
    years = [y for y in available_bracket_years(tax_data_dir) if y <= today.year]
    if not years:
        raise FactsUnavailable(
            f"{tax_data_dir}/us: no brackets_<year>.yaml at or before {today.year}")
    year = years[-1]
    us_stem, us_token = _US_FILES[filing_status]
    us_path = tax_data_dir / "us" / us_stem.format(year=year)
    ca_path = tax_data_dir / "ca" / f"brackets_{year}.yaml"
    bc_path = tax_data_dir / "bc" / f"brackets_{year}.yaml"
    for path in (us_path, ca_path, bc_path):
        if not path.exists():
            raise FactsUnavailable(
                f"{path}: missing — merrillfront's data/tax carries {year} for "
                "some jurisdictions but not this one; a year is all three or none")
    us, ca, bc = (_bracket_doc(path, year) for path in (us_path, ca_path, bc_path))

    if us.get("filing_status") != us_token:
        raise FactsUnavailable(
            f"{us_path}: filing_status {us.get('filing_status')!r}, expected "
            f"{us_token!r} for {filing_status}")

    inclusion = Decimal(str(ca["capital_gains_inclusion_rate"]))
    if inclusion != CAN_INCLUSION_RATE:
        raise FactsUnavailable(
            f"{ca_path}: capital_gains_inclusion_rate {inclusion} but this tool "
            f"applies {CAN_INCLUSION_RATE} "
            "— rebuild Merrillfront’s finplan-tax binary and restart the planner")
    bpa = ca["basic_personal_amount"]
    if not isinstance(bpa, dict) or not {"max", "min", "phaseout_start", "phaseout_end"} <= set(bpa):
        raise FactsUnavailable(
            f"{ca_path}: basic_personal_amount must be the two-tier "
            "{max, min, phaseout_start, phaseout_end} form")

    return Brackets(
        year=year,
        filing_status=filing_status,
        us_standard_deduction=_dec(us, "standard_deduction", us_path),
        us_ordinary=_thresholds(us, "brackets", us_path),
        us_ltcg=_thresholds(us, "ltcg_brackets", us_path),
        ca_federal=_thresholds(ca, "brackets", ca_path),
        ca_bpa_max=Decimal(str(bpa["max"])),
        ca_bpa_min=Decimal(str(bpa["min"])),
        ca_bpa_phaseout_start=Decimal(str(bpa["phaseout_start"])),
        ca_bpa_phaseout_end=Decimal(str(bpa["phaseout_end"])),
        ca_inclusion_rate=inclusion,
        bc=_thresholds(bc, "brackets", bc_path),
        bc_bpa=_dec(bc, "basic_personal_amount", bc_path),
        sources=(us_path, ca_path, bc_path),
    )


def _bracket_doc(path: Path, year: int) -> dict:
    doc = yaml.safe_load(path.read_text()) or {}
    if not isinstance(doc, dict):
        raise FactsUnavailable(f"{path}: not a mapping")
    if doc.get("base_year") != year:
        raise FactsUnavailable(
            f"{path}: base_year {doc.get('base_year')!r} does not match the "
            f"filename's {year}")
    return doc


def _dec(doc: dict, key: str, path: Path) -> Decimal:
    if key not in doc:
        raise FactsUnavailable(f"{path}: missing {key!r}")
    return Decimal(str(doc[key]))


def _thresholds(doc: dict, key: str, path: Path) -> tuple[Threshold, ...]:
    rows = doc.get(key)
    if not isinstance(rows, list) or not rows:
        raise FactsUnavailable(f"{path}: {key!r} missing or empty")
    out: list[Threshold] = []
    for row in rows:
        try:
            t = Decimal(str(row["threshold"]))
            r = Decimal(str(row["marginal_rate"]))
        except (KeyError, TypeError) as e:
            raise FactsUnavailable(
                f"{path}: {key} rows are {{threshold, marginal_rate}} ({e})") from e
        if not (0 <= r < 1):
            raise FactsUnavailable(f"{path}: {key} rate {r} out of range")
        out.append((t, r))
    if out[0][0] != 0:
        raise FactsUnavailable(f"{path}: {key} must start at threshold 0")
    if any(b[0] <= a[0] for a, b in zip(out, out[1:])):
        raise FactsUnavailable(f"{path}: {key} thresholds must ascend")
    return tuple(out)
