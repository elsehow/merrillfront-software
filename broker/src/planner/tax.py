"""Tax computation with marginal bracket awareness.

Loads a tax profile (income, brackets, filing status) and computes
marginal and effective rates for capital gains and dividends.
"""

from dataclasses import dataclass
from decimal import Decimal
from pathlib import Path
from typing import Any

import yaml

from .constants import DEFAULT_USD_CAD_RATE, NIIT_RATE
from .tax_math import compute_irs_netting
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

    def canada_basic_personal_at(self, taxable_income: Decimal) -> Decimal:
        """The federal BPA at this income (ITA §118(1.1))."""
        from .merrillfront_tax import compile_tax, evaluate
        return evaluate(compile_tax('basic_personal_amount', max=self.canada_basic_personal,
            min=self.canada_basic_personal_min if self.canada_basic_personal_min is not None else self.canada_basic_personal,
            start=self.canada_bpa_phaseout_start or 0, end=self.canada_bpa_phaseout_end or 0),
            {'income': taxable_income})['bpa']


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


def tax_on_income(income: Decimal, brackets: tuple[TaxBracket, ...]) -> Decimal:
    """Compute total tax on an income amount using progressive brackets."""
    from .merrillfront_tax import bracket_tax
    return bracket_tax(income, [(b.floor,b.rate) for b in brackets])


def marginal_rate(income: Decimal, brackets: tuple[TaxBracket, ...]) -> Decimal:
    """Right marginal rate from Merrillfront's tax expression."""
    from .merrillfront_tax import bracket_rate
    return bracket_rate(income, [(b.floor,b.rate) for b in brackets])


def estimate_annual_tax(
    profile: PortfolioTaxProfile,
    realized_st: Decimal,
    realized_lt: Decimal,
    projected_dividends: Decimal,
    realized_losses: Decimal,
    canada_net_capital_loss_cad: Decimal = Decimal("0"),
    ca_net_gains_cad: Decimal | None = None,
    fx_usd_cad: Decimal = DEFAULT_USD_CAD_RATE,
    *,
    carryforward_st: Decimal = Decimal("0"),
    carryforward_lt: Decimal = Decimal("0"),
    qualified_dividends_amount: Decimal | None = None,
    canadian_distributions_cad: Decimal | None = None,
) -> dict[str, Any]:
    """Estimate annual tax given a tax profile and investment income.

    CURRENCY CONTRACT: every US-side input and every returned figure is
    USD, EXCEPT ``ca_net_gains_cad`` and ``canada_net_capital_loss_cad``
    (CAD in, as their names say) and the returned ``ca_tax`` (CAD, the
    Canadian return's own number). ``fx_usd_cad`` converts between them,
    so pass the real rate — the default is a fallback, not a market rate.

    Args:
        profile: Tax profile with brackets and salary
        realized_st: Short-term realized gains (positive)
        realized_lt: Long-term realized gains (positive)
        projected_dividends: Projected annual dividend income
        realized_losses: Net realized losses (negative number, offsets gains)
        canada_net_capital_loss_cad: Unused net capital losses of other years,
            CAD, allowable basis (the CRA notice figure). Deducted from
            taxable capital gains, after the inclusion rate.
        ca_net_gains_cad: Canada's OWN measure of this year's net capital
            gain — CAD, ACB-based, deemed-acquisition reset applied (from
            shared native CAD basis). None means the Canadian estimate is
            unavailable; US lot gains cannot substitute for it.

    Returns:
        Dict with tax breakdown and marginal rates.
    """
    from .merrillfront_tax import engine_year, assess_year
    zero = Decimal(0)
    if fx_usd_cad <= 0 or min(carryforward_st, carryforward_lt, projected_dividends, canada_net_capital_loss_cad) < 0:
        raise ValueError('Invalid FX, carryforward or distributions')
    qualified = (projected_dividends if profile.qualified_dividends else zero) if qualified_dividends_amount is None else qualified_dividends_amount
    if not zero <= qualified <= projected_dividends:
        raise ValueError('Qualified dividends must be between zero and total distributions')
    v, receipt = assess_year(engine_year(
        profile, fx_cad_per_usd=fx_usd_cad,
        us_st=realized_st + min(zero, realized_losses), us_lt=realized_lt,
        us_dividends=projected_dividends, us_qualified=qualified,
        us_carry=(carryforward_st, carryforward_lt),
        ca_gain=zero if ca_net_gains_cad is None else ca_net_gains_cad,
        ca_distributions_cad=(projected_dividends * fx_usd_cad
                              if canadian_distributions_cad is None else canadian_distributions_cad),
        ca_bank=canada_net_capital_loss_cad))
    # Keep both countries on the same return. The US tax on dividends
    # affects the Canadian s. 20(11) deduction even before the credits.
    canada = v["canada"][0] if ca_net_gains_cad is not None else None
    ca_increment = None
    if canada is not None:
        baseline, _ = assess_year(engine_year(
            profile, fx_cad_per_usd=fx_usd_cad, us_carry=(carryforward_st, carryforward_lt),
            ca_bank=canada_net_capital_loss_cad))
        ca_increment = canada["regular_tax"] - baseline["canada"][0]["regular_tax"]
    warnings = ["US tax is before foreign tax credits; Canadian tax covers the configured owner only. Combined household tax is unavailable without complete Canadian basis and source/category inputs.",
                "Assessed by the proved tax engine using declared household incomes, dates of birth and enacted statutory figures."]
    if canada is None:
        warnings.append("Canadian tax unavailable: a Canadian ACB gain is required.")
    return {
        "total_tax": None,
        "us_tax": v['us_before_credits'],
        "us_regular_tax": v['us_regular'],
        "niit": v['us_niit'],
        "magi": v['us_agi'],
        "net_investment_income": v['us_nii'],
        "ca_tax": canada['regular_tax'] if canada is not None else None,
        "ca_before_credits": canada['before_credits'] if canada is not None else None,
        "ca_minimum_tax": canada['minimum_tax'] if canada is not None else None,
        "ca_tax_usd": canada['regular_tax'] / fx_usd_cad if canada is not None else None,
        "ca_topup": None,
        "ftc": None,
        "warnings": warnings,
        "ordinary_tax": v['us_ordinary_tax'],
        "lt_tax": v['us_lt_tax'],
        "ordinary_income": v['us_ordinary_income'],
        "lt_income": v['us_lt_income'],
        "marginal_ordinary_rate": v['us_ordinary_rate'],
        "marginal_lt_rate": v['us_lt_rate'],
        "ca_marginal_rate": canada['marginal_rate'] if canada is not None else None,
        "ca_investment_tax": ca_increment,
        "loss_offset_used": max(zero, -realized_losses) + carryforward_st + carryforward_lt
                            + max(zero, -realized_st) + max(zero, -realized_lt)
                            - sum(v['us_losses']),
        "loss_carryforward": sum(v['us_losses']),
        "loss_carryforward_st": v['us_losses'][0],
        "loss_carryforward_lt": v['us_losses'][1],
        "engine_receipt": receipt,
    }


def estimate_canadian_tax(
    profile: PortfolioTaxProfile,
    total_cap_gains: Decimal,
    projected_dividends: Decimal,
    realized_losses: Decimal,
    net_capital_loss_cad: Decimal = Decimal("0"),
    fx_usd_cad: Decimal = DEFAULT_USD_CAD_RATE,
) -> dict[str, Any]:
    """Estimate Canadian federal + BC tax on the account owner's income.

    Canada taxes worldwide income. Capital gains are included at 50%.
    Foreign dividends (US stocks) have no dividend tax credit — full
    inclusion. FTC claimed against US taxes paid (handled by caller).

    Args:
        profile: Tax profile with Canadian brackets
        total_cap_gains: Net capital gains (ST + LT, Canada doesn't
            distinguish), CAD
        projected_dividends: Projected dividend income, CAD
        realized_losses: Net realized losses (offsets gains), CAD
        net_capital_loss_cad: Unused net capital losses of other years, CAD,
            ALLOWABLE basis — the figure a CRA notice states. Deducted from
            TAXABLE capital gains under ITA 111(1)(b), not from gross ones.
        fx_usd_cad: CAD per USD. The owner's declared Canadian member
            incomes are already in CAD; they are not recomputed from the
            profile's aggregate USD search income.
    """
    from .merrillfront_tax import engine_year, assess_year
    zero = Decimal(0)
    if fx_usd_cad <= 0 or net_capital_loss_cad < 0 or projected_dividends < 0:
        raise ValueError('Invalid FX, Canadian loss bank or distributions')

    def assess(gain, distributions):
        result, receipt = assess_year(engine_year(
            profile, fx_cad_per_usd=fx_usd_cad, ca_gain=gain,
            ca_distributions_cad=distributions, ca_bank=net_capital_loss_cad))
        return result['canada'][0], receipt

    v, receipt = assess(total_cap_gains + realized_losses, projected_dividends)
    baseline, _ = assess(zero, zero)
    return {
        'total_tax': v['regular_tax'], 'federal_tax': v['federal_tax'], 'bc_tax': v['bc_tax'],
        'investment_tax': v['regular_tax'] - baseline['regular_tax'],
        # Minimum-tax excess is included in before_credits, separate here to
        # preserve the API's regular-tax/possible-prepayment distinction.
        'minimum_tax': v['minimum_tax'], 'marginal_rate': v['marginal_rate'],
        'taxable_gains': v['taxable_gain'], 'taxable_dividends': projected_dividends,
        'loss_carryforward_applied': v['loss_applied'], 'loss_carryforward': v['losses'],
        'engine_receipt': receipt,
    }
