"""Tests for tax computation with marginal brackets."""

from decimal import Decimal
from pathlib import Path

import pytest

from src.planner.runtime import config_dir

from src.planner.tax import (
    EngineMember,
    TaxBracket,
    PortfolioTaxProfile,
    estimate_annual_tax,
    estimate_canadian_tax,
    load_tax_profile,
    marginal_rate,
    tax_on_income,
)

BRACKETS_SIMPLE = (
    TaxBracket(Decimal("0"), Decimal("10000"), Decimal("0.10")),
    TaxBracket(Decimal("10000"), Decimal("50000"), Decimal("0.20")),
    TaxBracket(Decimal("50000"), None, Decimal("0.30")),
)


class TestTaxOnIncome:
    def test_zero_income(self):
        assert tax_on_income(Decimal("0"), BRACKETS_SIMPLE) == Decimal("0")

    def test_negative_income(self):
        assert tax_on_income(Decimal("-5000"), BRACKETS_SIMPLE) == Decimal("0")

    def test_within_first_bracket(self):
        # $5000 at 10% = $500
        assert tax_on_income(Decimal("5000"), BRACKETS_SIMPLE) == Decimal("500")

    def test_spans_two_brackets(self):
        # $10000 at 10% + $10000 at 20% = $1000 + $2000 = $3000
        assert tax_on_income(Decimal("20000"), BRACKETS_SIMPLE) == Decimal("3000")

    def test_spans_all_brackets(self):
        # $10000 at 10% + $40000 at 20% + $10000 at 30% = $1000 + $8000 + $3000
        assert tax_on_income(Decimal("60000"), BRACKETS_SIMPLE) == Decimal("12000")


class TestMarginalRate:
    def test_in_first_bracket(self):
        assert marginal_rate(Decimal("5000"), BRACKETS_SIMPLE) == Decimal("0.10")

    def test_in_second_bracket(self):
        assert marginal_rate(Decimal("25000"), BRACKETS_SIMPLE) == Decimal("0.20")

    def test_in_top_bracket(self):
        assert marginal_rate(Decimal("100000"), BRACKETS_SIMPLE) == Decimal("0.30")

    def test_at_bracket_boundary(self):
        # At exactly $10000, you're in the second bracket (income > floor)
        assert marginal_rate(Decimal("10001"), BRACKETS_SIMPLE) == Decimal("0.20")


class TestEstimateAnnualTax:
    def _profile(self) -> PortfolioTaxProfile:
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

    def test_salary_only(self):
        """No investment income — just salary tax."""
        result = estimate_annual_tax(
            self._profile(),
            realized_st=Decimal("0"),
            realized_lt=Decimal("0"),
            projected_dividends=Decimal("0"),
            realized_losses=Decimal("0"),
        )
        # The engine uses enacted 2026 figures: 300000 - 32200 = 267800.
        assert result["ordinary_income"] == Decimal("267800")
        assert result["us_tax"] > 0
        assert result["ca_tax"] is None  # no Canadian ACB supplied
        assert result["total_tax"] is None
        assert result["ca_topup"] is None
        assert result["marginal_ordinary_rate"] == Decimal("0.24")

    def test_losses_offset_st_first(self):
        """Losses offset ST gains before LT gains."""
        result = estimate_annual_tax(
            self._profile(),
            realized_st=Decimal("10000"),
            realized_lt=Decimal("5000"),
            projected_dividends=Decimal("0"),
            realized_losses=Decimal("-12000"),
        )
        # $12K losses: first offset $10K ST (all gone), then $2K of LT
        assert result["lt_income"] == Decimal("3000")  # 5000 - 2000
        # ST gains fully offset
        assert result["ordinary_income"] == Decimal("267800")  # salary only

    def test_loss_carryforward_cap(self):
        """Excess losses beyond gains capped at $3000 ordinary offset."""
        result = estimate_annual_tax(
            self._profile(),
            realized_st=Decimal("0"),
            realized_lt=Decimal("0"),
            projected_dividends=Decimal("0"),
            realized_losses=Decimal("-50000"),
        )
        # No gains to offset, so $3000 offsets ordinary, rest is carryforward
        assert result["ordinary_income"] == Decimal("264800")  # 267800 - 3000
        assert result["loss_carryforward"] == Decimal("47000")  # 50000 - 3000

    def test_qualified_dividends_use_lt_rate(self):
        """Qualified dividends taxed at LT cap gains rate, not ordinary."""
        result = estimate_annual_tax(
            self._profile(),
            realized_st=Decimal("0"),
            realized_lt=Decimal("0"),
            projected_dividends=Decimal("44000"),
            realized_losses=Decimal("0"),
        )
        # Dividends go to lt_income, not ordinary
        assert result["lt_income"] == Decimal("44000")
        assert result["ordinary_income"] == Decimal("267800")  # salary only


    def test_lt_gains_stack_on_ordinary_income(self):
        """LT gains start where ordinary income stopped (IRC §1(h))."""
        profile = self._profile()
        result = estimate_annual_tax(
            profile,
            realized_st=Decimal("0"),
            realized_lt=Decimal("100000"),
            projected_dividends=Decimal("0"),
            realized_losses=Decimal("0"),
        )
        # Taxable salary 267800 already fills the 0% band (ceiling 98900),
        # so all 100K of gain falls in the 15% band: 15,000.
        # NIIT is statutory, including when a legacy search profile disables it.
        assert result["lt_tax"] == Decimal("15000")
        assert result["niit"] == Decimal("3800")
        assert result["us_tax"] - result["us_regular_tax"] == Decimal("3800")

    def test_lt_gains_do_not_reuse_the_zero_band(self):
        """A gain that crosses a bracket pays the higher rate on the excess."""
        profile = self._profile()
        base = estimate_annual_tax(
            profile, realized_st=Decimal("0"), realized_lt=Decimal("0"),
            projected_dividends=Decimal("0"), realized_losses=Decimal("0"),
        )
        result = estimate_annual_tax(
            profile,
            realized_st=Decimal("0"),
            realized_lt=Decimal("500000"),
            projected_dividends=Decimal("0"),
            realized_losses=Decimal("0"),
        )
        # Enacted stack: 267800..613700 at 15% = 51,885;
        # 613700..767800 at 20% = 30,820, plus 19,000 statutory NIIT.
        assert result["lt_tax"] == Decimal("82705")
        assert result["us_tax"] - base["us_tax"] == Decimal("101705")

    def test_combined_unavailable_without_source_specific_credits(self):
        """Never substitute salary proportions for source/category-specific FTC."""
        result = estimate_annual_tax(
            self._profile(),
            realized_st=Decimal("0"),
            realized_lt=Decimal("20000"),
            projected_dividends=Decimal("44000"),
            realized_losses=Decimal("0"),
        )
        assert result["total_tax"] is None
        assert result["ftc"] is None
        assert result["warnings"]

    def test_ca_marginal_rate(self):
        """Canadian marginal rate is federal + BC combined."""
        result = estimate_annual_tax(
            self._profile(),
            realized_st=Decimal("0"),
            realized_lt=Decimal("0"),
            projected_dividends=Decimal("0"),
            realized_losses=Decimal("0"),
            ca_net_gains_cad=Decimal("0"),
        )
        # Declared C$219,200 wages less enhanced CPP lands in the enacted
        # 29% federal + 16.8% BC bands, not the old custom search tables.
        assert result["ca_marginal_rate"] == Decimal("0.458")


class TestEstimateCanadianTax:
    def _profile(self) -> PortfolioTaxProfile:
        return TestEstimateAnnualTax._profile(TestEstimateAnnualTax())

    def test_cap_gains_50_pct_inclusion(self):
        """Capital gains taxed at 50% inclusion in Canada."""
        result = estimate_canadian_tax(
            self._profile(),
            fx_usd_cad=Decimal("1"),
            total_cap_gains=Decimal("100000"),
            projected_dividends=Decimal("0"),
            realized_losses=Decimal("0"),
        )
        assert result["taxable_gains"] == Decimal("50000")  # 50% of 100K

    def test_losses_offset_gains(self):
        """Losses reduce gains before inclusion."""
        result = estimate_canadian_tax(
            self._profile(),
            fx_usd_cad=Decimal("1"),
            total_cap_gains=Decimal("100000"),
            projected_dividends=Decimal("0"),
            realized_losses=Decimal("-60000"),
        )
        # Net gains = 40K, taxable = 20K (50% inclusion)
        assert result["taxable_gains"] == Decimal("20000")

    def test_minimum_tax_on_gain_sheltered_by_prior_losses(self):
        """A carried loss removes regular tax on the gain but only half the minimum-tax base."""
        kwargs = dict(projected_dividends=Decimal("0"), realized_losses=Decimal("0"))
        idle = estimate_canadian_tax(self._profile(), total_cap_gains=Decimal("0"), **kwargs)
        sheltered = estimate_canadian_tax(
            self._profile(), total_cap_gains=Decimal("2000000"),
            net_capital_loss_cad=Decimal("1000000"), **kwargs)
        assert sheltered["taxable_gains"] == 0
        assert idle["minimum_tax"] == 0
        # Regular tax moves only by the basic-amount phaseout; minimum tax is six figures.
        assert sheltered["total_tax"] - idle["total_tax"] < Decimal("1000")
        assert sheltered["minimum_tax"] > Decimal("100000")

    def test_dividends_fully_taxable(self):
        """Foreign dividends have no Canadian dividend credit."""
        result = estimate_canadian_tax(
            self._profile(),
            fx_usd_cad=Decimal("1"),
            total_cap_gains=Decimal("0"),
            projected_dividends=Decimal("44000"),
            realized_losses=Decimal("0"),
        )
        assert result["taxable_dividends"] == Decimal("44000")
        assert result["investment_tax"] > 0

    def test_bc_bpa_is_a_nonrefundable_credit(self):
        """BC BPA reduces tax at the lowest credit rate, not taxable income."""
        from dataclasses import replace
        # Interest isolates the enacted BC basic credit from payroll credits.
        profile = replace(self._profile(), members=(
            EngineMember(1980, (("OrdinaryInterest", Decimal(160000), Decimal(160000)),)),
            EngineMember(1982)))
        result = estimate_canadian_tax(
            profile, total_cap_gains=Decimal(50000), projected_dividends=Decimal(10000),
            realized_losses=Decimal(0), fx_usd_cad=Decimal(1))
        # C$195k taxable fills the first five bands and C$4,595 of the
        # 16.8% band: C$19,429.0258, less the C$13,216 BPA × 5.6%
        # credit of C$740.096. The return rounds their difference down.
        assert result['bc_tax'] == Decimal('18688.92')

    def test_declared_cad_income_does_not_change_with_scenario_fx(self):
        """The engine reads member CAD income, never aggregate USD times FX."""
        profile = self._profile()
        kwargs = dict(total_cap_gains=Decimal("50000"), projected_dividends=Decimal("0"),
                      realized_losses=Decimal("0"))
        at_par = estimate_canadian_tax(profile, fx_usd_cad=Decimal("1"), **kwargs)
        converted = estimate_canadian_tax(profile, fx_usd_cad=Decimal("1.25"), **kwargs)
        # The engine assesses in cents of USD internally, so conversions may
        # differ by cents; they must never move C$219,200 into another band.
        assert abs(converted['total_tax'] - at_par['total_tax']) < Decimal('.10')
        assert converted['marginal_rate'] == at_par['marginal_rate']

    def test_inclusion_stays_flat_above_250k(self):
        """Gains above $250K keep the 50% rate — no tier is in force."""
        result = estimate_canadian_tax(
            self._profile(),
            fx_usd_cad=Decimal("1"),
            total_cap_gains=Decimal("400000"),
            projected_dividends=Decimal("0"),
            realized_losses=Decimal("0"),
        )
        assert result["taxable_gains"] == Decimal("200000")

    def test_loss_carryforward_reduces_gains_before_inclusion(self):
        """Prior-year losses reduce net gains before inclusion rate is applied."""
        result = estimate_canadian_tax(
            self._profile(),
            fx_usd_cad=Decimal("1"),
            total_cap_gains=Decimal("100000"),
            projected_dividends=Decimal("0"),
            realized_losses=Decimal("0"),
            net_capital_loss_cad=Decimal("40000"),
        )
        # 100K gross → 50K taxable, then the 40K allowable balance:
        # 10K taxable capital gain remains.
        assert result["taxable_gains"] == Decimal("10000")
        assert result["loss_carryforward_applied"] == Decimal("40000")

    def test_loss_carryforward_capped_at_net_gains(self):
        """Carryforward can't exceed net gains (no negative taxable gains)."""
        result = estimate_canadian_tax(
            self._profile(),
            fx_usd_cad=Decimal("1"),
            total_cap_gains=Decimal("20000"),
            projected_dividends=Decimal("0"),
            realized_losses=Decimal("0"),
            net_capital_loss_cad=Decimal("50000"),
        )
        # 20K gross → 10K taxable, so only 10K of the 50K balance is used.
        assert result["taxable_gains"] == Decimal("0")
        assert result["loss_carryforward_applied"] == Decimal("10000")

    def test_loss_carryforward_applies_after_inclusion(self):
        """The balance comes off the TAXABLE gain, not the gross one.

        A CRA notice states "unused net capital losses from other years"
        on the allowable basis and says they "reduce any taxable capital
        gains". Deducting from the gross gain instead halves the shelter.
        """
        result = estimate_canadian_tax(
            self._profile(),
            fx_usd_cad=Decimal("1"),
            total_cap_gains=Decimal("400000"),
            projected_dividends=Decimal("0"),
            realized_losses=Decimal("0"),
            net_capital_loss_cad=Decimal("200000"),
        )
        # 400K gross → 200K taxable, and the 200K balance covers it all.
        assert result["taxable_gains"] == Decimal("0")
        assert result["loss_carryforward_applied"] == Decimal("200000")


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


class TestOptimizerRates:
    """The solver's flat rates are the FTC composite, not US-only."""

    def _engine(self):
        from src.planner.tax_engine import TaxEngine, load_tax_profile
        from .conftest import load_live_bundle_or_skip
        facts = load_live_bundle_or_skip().config.facts
        return TaxEngine(load_tax_profile(config_dir() / "tax_profile.yaml", facts))

    def test_us_characters_have_distinct_rates(self):
        """Canada prices gains identically regardless of holding period,
        and binds via the FTC — the LT-waiting prize is ~zero, not the
        old 8-point ST/LT spread."""
        rates = self._engine().optimizer_rates(300_000)
        assert rates.short_term == pytest.approx(.24 + .038)
        assert rates.long_term == pytest.approx(.15 + .038)

    def test_niit_stacks_above_threshold(self):
        engine = self._engine()
        at_income = engine.optimizer_rates(300_000)
        # CA top composite 53.5% x 50% inclusion + uncredited 3.8% NIIT.
        assert at_income.long_term == pytest.approx(0.15 + 0.038)
        below = engine.optimizer_rates(100_000)
        assert below.long_term == pytest.approx(0.0)  # standard deduction leaves income in 0% band

    def test_niit_turns_on_magi_not_salary(self):
        """§1411 is on MAGI. A salary under $250K with $60K of dividends
        and realized gains expected this year is over it, so the marginal
        gain bears NIIT — the salary-only test said otherwise."""
        engine = self._engine()
        assert engine.optimizer_rates(200_000).long_term == pytest.approx(0.15)
        assert engine.optimizer_rates(200_000, investment_income=60_000).long_term \
            == pytest.approx(0.15 + 0.038)
        # Net realized LOSSES do not lower MAGI below salary here.
        assert engine.optimizer_rates(300_000, investment_income=0).long_term \
            == pytest.approx(0.15 + 0.038)
