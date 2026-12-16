"""Tax profile model and marginal rate lookups."""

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

    def compute_niit(self, magi: float, investment_income: float) -> float:
        """Compute Net Investment Income Tax.

        NIIT = niit_rate × min(net_investment_income, MAGI - threshold).
        Returns 0 if MAGI is below threshold or NIIT is disabled.
        """
        from .merrillfront_tax import evaluate_bridge
        result = evaluate_bridge('niit', {'magi': magi, 'nii': investment_income},
                                 threshold=self.niit_threshold,
                                 rate=self.niit_rate if self.niit_threshold > 0 else 0)
        return float(result['niit'])

    def marginal_ordinary_rate(self, taxable_income: float) -> float:
        """Marginal ordinary income tax rate at the given income level."""
        return _marginal_rate(self.ordinary_brackets, taxable_income)

    def marginal_cap_gains_rate(self, taxable_income: float) -> float:
        """Marginal capital gains tax rate at the given income level."""
        return _marginal_rate(self.capital_gains_brackets, taxable_income)

    def next_bracket_threshold(
        self, taxable_income: float, bracket_type: str = "ordinary"
    ) -> float:
        """Next bracket boundary above taxable_income. Returns inf if in top bracket."""
        brackets = (
            self.ordinary_brackets
            if bracket_type == "ordinary"
            else self.capital_gains_brackets
        )
        for threshold, _ in brackets:
            if threshold > taxable_income:
                return threshold
        return float("inf")


def _marginal_rate(brackets: list[tuple[float, float]], income: float) -> float:
    """Look up marginal rate in a sorted bracket table."""
    from .merrillfront_tax import bracket_rate
    return float(bracket_rate(income, brackets))


def compute_taxes(taxable_income: float, brackets: list[tuple[float, float]]) -> float:
    from .merrillfront_tax import bracket_tax
    return float(bracket_tax(taxable_income, brackets))


@dataclass(frozen=True)
class WithdrawalCost:
    """Tax cost of withdrawing $1 from an account."""

    marginal_rate: float
    tax_on_dollar: float
    net_per_dollar: float

    def gross_up(self, net_needed: float) -> float:
        """How much to withdraw gross to receive *net_needed* after tax."""
        return net_needed / self.net_per_dollar


@dataclass(frozen=True)
class OptimizerRates:
    """Flat marginal tax rates for the portfolio optimizer."""

    short_term: float
    long_term: float


class TaxEngine:
    """Unified tax rate API wrapping a TaxProfile."""

    def __init__(self, profile: TaxProfile) -> None:
        self._profile = profile

    @property
    def profile(self) -> TaxProfile:
        return self._profile

    def withdrawal_cost(
        self,
        running_income: float,
        withdrawal_type: str,
        gain_fraction: float = 0.0,
        early_penalty: float = 0.0,
    ) -> WithdrawalCost:
        """Compute the marginal tax cost of a $1 withdrawal.

        Args:
            running_income: Taxable income already recognized this period.
            withdrawal_type: One of "ordinary_income", "capital_gains",
                "tax_free", "none".
            gain_fraction: Fraction of the withdrawal that is taxable gain
                (relevant for capital_gains only).
            early_penalty: Per-dollar early-withdrawal penalty (e.g. 0.10).
        """
        if withdrawal_type in ("tax_free", "none"):
            marginal = 0.0
            tax = early_penalty
        elif withdrawal_type == "ordinary_income":
            marginal = self._profile.marginal_ordinary_rate(running_income)
            tax = marginal + early_penalty
        elif withdrawal_type == "capital_gains":
            marginal = self._profile.marginal_cap_gains_rate(running_income)
            tax = gain_fraction * marginal + early_penalty
        else:
            raise ValueError(f"Unknown withdrawal_type: {withdrawal_type!r}")

        return WithdrawalCost(
            marginal_rate=marginal,
            tax_on_dollar=tax,
            net_per_dollar=1.0 - tax,
        )

    def optimizer_rates(
        self, expected_income: float, investment_income: float = 0.0,
    ) -> OptimizerRates:
        """US marginal rates before credits, with NIIT at actual MAGI.

        Canadian costs and the Canadian loss bank are priced separately.
        The standard deduction affects brackets, not the NIIT threshold.
        """
        from .merrillfront_tax import bridge_slopes, parameters
        p = self._profile
        us_policy = {
            'ordinary': p.ordinary_brackets, 'long_term': p.capital_gains_brackets,
            'deduction': p.standard_deduction, 'loss_cap': parameters(p.filing_status)['loss_cap'],
            'niit_threshold': p.niit_threshold, 'niit_rate': p.niit_rate if p.niit_threshold > 0 else 0,
        }
        ca_policy = {'federal': [], 'bc': [], 'inclusion': 1, 'bpa_max': 0, 'bpa_min': 0,
                     'bpa_start': 0, 'bpa_end': 0, 'bc_bpa': 0}
        inputs = dict.fromkeys(('st', 'lt', 'ca_ordinary', 'ca_gain', 'ca_bank'), 0)
        inputs.update(salary=expected_income, distributions=investment_income,
                      qualified=investment_income)
        slopes = bridge_slopes('annual', inputs, {'st': 'us_tax', 'lt': 'us_tax'},
                               us=us_policy, ca=ca_policy)
        return OptimizerRates(short_term=float(slopes['st']), long_term=float(slopes['lt']))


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
