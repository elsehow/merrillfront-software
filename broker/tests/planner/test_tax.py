"""Tests for tax computation with marginal brackets."""

from decimal import Decimal

from src.planner.tax import (
    EngineMember,
    PortfolioTaxProfile,
)


def profile() -> PortfolioTaxProfile:
    return PortfolioTaxProfile(
        filing_status="married_filing_jointly",
        expected_salary=Decimal("300000"),
        standard_deduction=Decimal("31400"),
        qualified_dividends=True,
        canada_salary=Decimal("160000"),
        # Invented: the owner earns the Canadian salary, the spouse the
        # rest of the household's, both under 65.
        members=(EngineMember(1980, (("EmploymentSalary", Decimal("160000"), Decimal("219200")),)),
                 EngineMember(1982, (("EmploymentSalary", Decimal("140000"), Decimal("191800")),))),
    )


class TestLoadPortfolioTaxProfile:
    def test_loads_config(self, live_bundle):
        """The live profile: this tool's inputs from tax_profile.yaml, the
        statutory tables from merrillfront's data/tax (2026 schedule)."""
        profile = live_bundle.tax_profile
        assert profile.filing_status == "married_filing_jointly"
        # Incomes come from the plan's income: streams at the export's FX;
        # the inputs are configured there, so pin the relationships.
        assert profile.expected_salary > 0
        assert profile.canada_salary_cad > 0
        assert profile.expected_salary >= profile.canada_salary
        assert profile.brackets_year >= 2026
        if profile.brackets_year == 2026:
            # Rev. Proc. 2025-32 / CRA 2026 indexation / BC Budget 2026 — the
            # figures the hand-typed tables here had wrong until 2026-09-02.
            assert profile.standard_deduction == Decimal("32200")
