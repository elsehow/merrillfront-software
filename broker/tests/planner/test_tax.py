"""Tests for tax computation with marginal brackets."""

from decimal import Decimal

from src.planner.tax import (
    EngineMember,
    TaxBracket,
    PortfolioTaxProfile,
)


def profile() -> PortfolioTaxProfile:
    return PortfolioTaxProfile(
        filing_status="married_filing_jointly",
        expected_salary=Decimal("300000"),
        standard_deduction=Decimal("31400"),
        ordinary_brackets=(
            TaxBracket(Decimal("0"), Decimal("23850"), Decimal("0.10")),
            TaxBracket(Decimal("23850"), Decimal("96950"), Decimal("0.12")),
            TaxBracket(Decimal("96950"), Decimal("206700"), Decimal("0.22")),
            TaxBracket(Decimal("206700"), Decimal("394600"), Decimal("0.24")),
            TaxBracket(Decimal("394600"), None, Decimal("0.32")),
        ),
        lt_cap_gains_brackets=(
            TaxBracket(Decimal("0"), Decimal("96700"), Decimal("0.00")),
            TaxBracket(Decimal("96700"), Decimal("600050"), Decimal("0.15")),
            TaxBracket(Decimal("600050"), None, Decimal("0.20")),
        ),
        qualified_dividends=True,
        canada_salary=Decimal("160000"),
        canada_federal_brackets=(
            TaxBracket(Decimal("0"), Decimal("57375"), Decimal("0.15")),
            TaxBracket(Decimal("57375"), Decimal("114750"), Decimal("0.205")),
            TaxBracket(Decimal("114750"), Decimal("158468"), Decimal("0.26")),
            TaxBracket(Decimal("158468"), Decimal("220000"), Decimal("0.29")),
            TaxBracket(Decimal("220000"), None, Decimal("0.33")),
        ),
        canada_bc_brackets=(
            TaxBracket(Decimal("0"), Decimal("47937"), Decimal("0.0506")),
            TaxBracket(Decimal("47937"), Decimal("95875"), Decimal("0.077")),
            TaxBracket(Decimal("95875"), Decimal("110076"), Decimal("0.105")),
            TaxBracket(Decimal("110076"), Decimal("133664"), Decimal("0.1229")),
            TaxBracket(Decimal("133664"), None, Decimal("0.147")),
        ),
        canada_basic_personal=Decimal("16129"),
        canada_bc_basic_personal=Decimal("12580"),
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
        assert Decimal("0.6") < profile.income_fx_cad_usd < Decimal("0.9")
        assert profile.canada_salary_cad > 0
        assert profile.canada_salary == profile.canada_salary_cad * profile.income_fx_cad_usd
        assert profile.expected_salary >= profile.canada_salary
        assert profile.brackets_year >= 2026
        assert len(profile.ordinary_brackets) == 7
        assert len(profile.lt_cap_gains_brackets) == 3
        assert len(profile.canada_federal_brackets) == 5
        assert len(profile.canada_bc_brackets) == 7
        if profile.brackets_year == 2026:
            # Rev. Proc. 2025-32 / CRA 2026 indexation / BC Budget 2026 — the
            # figures the hand-typed tables here had wrong until 2026-09-02.
            assert profile.standard_deduction == Decimal("32200")
            assert profile.ordinary_brackets[1].floor == Decimal("24800")
            assert profile.lt_cap_gains_brackets[1].floor == Decimal("98900")
            assert profile.canada_federal_brackets[0].rate == Decimal("0.14")
            assert profile.canada_federal_brackets[3].floor == Decimal("181440")
            assert profile.canada_bc_brackets[0].rate == Decimal("0.056")
            assert profile.canada_basic_personal == Decimal("16452")
            assert profile.canada_basic_personal_min == Decimal("14829")
