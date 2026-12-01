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
    active_export_pair, ordinary_income,
)


@dataclass(frozen=True)
class TaxBracket:
    """A single tax bracket: [floor, ceiling, rate]."""

    floor: Decimal
    ceiling: Decimal | None  # None = no limit
    rate: Decimal


@dataclass(frozen=True)
class PortfolioTaxProfile:
    """Tax profile for the IBKR portfolio dashboard's capital-gains/dividend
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
    """The CA filer's income in CAD as the plan declares it. When set,
    estimate_canadian_tax uses it directly instead of canada_salary × FX."""
    income_fx_cad_usd: Decimal | None = None
    """The CAD→USD rate the incomes were converted at (the export's own)."""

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
    from .merrillfront_tax import annual_program, evaluate
    zero = Decimal(0)
    if fx_usd_cad <= 0 or min(carryforward_st, carryforward_lt, projected_dividends) < 0:
        raise ValueError('Invalid FX, carryforward or distributions')
    qualified = (projected_dividends if profile.qualified_dividends else zero) if qualified_dividends_amount is None else qualified_dividends_amount
    if not zero <= qualified <= projected_dividends:
        raise ValueError('Qualified dividends must be between zero and total distributions')
    v = evaluate(annual_program(profile), {
        'salary': profile.expected_salary, 'distributions': projected_dividends, 'qualified': qualified,
        'st': realized_st + min(zero, realized_losses) - carryforward_st, 'lt': realized_lt - carryforward_lt,
        'ca_ordinary': zero, 'ca_gain': zero, 'ca_bank': zero,
    })
    total_tax, ordinary_tax, lt_tax, niit = (v[k] for k in ('us_tax', 'ordinary_tax', 'lt_tax', 'niit'))
    ordinary_income, lt_income, magi, net_investment_income = (v[k] for k in ('ordinary_income', 'lt_income', 'magi', 'nii'))
    ordinary_marginal = marginal_rate(ordinary_income, profile.ordinary_brackets)
    lt_marginal = marginal_rate(ordinary_income + lt_income, profile.lt_cap_gains_brackets)
    # No CAD ACB result means unavailable, never a substituted US gain.
    ca_results = None if ca_net_gains_cad is None else estimate_canadian_tax(
        profile, ca_net_gains_cad, projected_dividends * fx_usd_cad if canadian_distributions_cad is None else canadian_distributions_cad, zero,
        net_capital_loss_cad=canada_net_capital_loss_cad, fx_usd_cad=fx_usd_cad,
    )
    # A household combined estimate requires source/category/owner-specific
    # FTC calculations and both Canadian returns. A salary-weighted credit
    # is not an estimate of that liability. Keep uncredited jurisdictions separate.
    warnings = ["US tax is before foreign tax credits; Canadian tax covers the configured owner only. Combined household tax is unavailable without source/category credit calculations."]
    if ca_results is None:
        warnings.append("Canadian tax unavailable: a Canadian ACB gain is required.")
    return {
        "total_tax": None,
        "us_tax": total_tax,
        "us_regular_tax": ordinary_tax + lt_tax,
        "niit": niit,
        "magi": magi,
        "net_investment_income": net_investment_income,
        "ca_tax": ca_results["total_tax"] if ca_results else None,
        "ca_tax_usd": ca_results["total_tax"] / fx_usd_cad if ca_results else None,
        "ca_topup": None,
        "ftc": None,
        "warnings": warnings,
        "ordinary_tax": ordinary_tax,
        "lt_tax": lt_tax,
        "ordinary_income": ordinary_income,
        "lt_income": lt_income,
        "marginal_ordinary_rate": ordinary_marginal,
        "marginal_lt_rate": lt_marginal,
        "ca_marginal_rate": ca_results["marginal_rate"] if ca_results else None,
        "ca_investment_tax": ca_results["investment_tax"] if ca_results else None,
        "loss_offset_used": max(zero, -realized_losses) + carryforward_st + carryforward_lt
                            + max(zero, -realized_st) + max(zero, -realized_lt)
                            - v["carryforward_st"] - v["carryforward_lt"],
        "loss_carryforward": v["carryforward_st"] + v["carryforward_lt"],
        "loss_carryforward_st": v["carryforward_st"],
        "loss_carryforward_lt": v["carryforward_lt"],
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
        fx_usd_cad: Converts profile.canada_salary (a USD figure) into the
            CAD bracket space everything else here lives in. Until
            2026-08-09 the salary went in unconverted, under-placing the
            bracket by ~C$50K of income.
    """
    from .merrillfront_tax import annual_program, evaluate
    zero = Decimal(0)
    salary = profile.canada_salary_cad if profile.canada_salary_cad is not None else profile.canada_salary * fx_usd_cad
    inputs = {'salary': zero, 'distributions': zero, 'qualified': zero, 'st': zero, 'lt': zero,
              'ca_ordinary': salary+projected_dividends, 'ca_gain': total_cap_gains+realized_losses, 'ca_bank': net_capital_loss_cad}
    program = annual_program(profile)
    v = evaluate(program, inputs)
    baseline = evaluate(program, {**inputs, 'ca_ordinary': salary, 'ca_gain': zero})
    total_taxable = max(zero, salary+projected_dividends+v['ca_taxable_gain'])
    return {
        'total_tax': v['ca_tax_cad'], 'federal_tax': v['ca_federal_tax'], 'bc_tax': v['ca_bc_tax'],
        'investment_tax': v['ca_tax_cad']-baseline['ca_tax_cad'],
        # Minimum tax above regular tax (ITA 127.5). Recoverable over seven years
        # by a continuing resident, so it is reported beside total_tax, not in it.
        'minimum_tax': v['ca_minimum_tax_cad'],
        'marginal_rate': marginal_rate(total_taxable, profile.canada_federal_brackets)+marginal_rate(total_taxable, profile.canada_bc_brackets),
        'taxable_gains': v['ca_taxable_gain'], 'taxable_dividends': projected_dividends,
        'loss_carryforward_applied': net_capital_loss_cad-min(net_capital_loss_cad, v['ca_bank']),
    }
