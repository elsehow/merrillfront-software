"""Mixed-currency incomes come from the selected plan and its pinned FX row."""

from datetime import date
from decimal import Decimal
from pathlib import Path

import pytest

from src.planner import clock
from src.planner.config import load_all, load_config
from src.planner.facts import (
    FactsUnavailable, export_fx_cad_usd, load_facts, ordinary_income,
)
from src.planner.tax import EngineMember, PortfolioTaxProfile, TaxBracket, estimate_canadian_tax

from .test_config import HOUSEHOLD, POSITIONS_STUB, _sibling_plan


def _with_income(extra: str) -> str:
    """HOUSEHOLD with more `income:` entries (HOUSEHOLD's last key is
    `accounts:`, so appending would put them there)."""
    return HOUSEHOLD.replace("ca_net_capital_loss_carryforward:",
                             extra.strip("\n") + "\nca_net_capital_loss_carryforward:")


def _facts(tmp_path: Path, household: str = HOUSEHOLD):
    cfg = _sibling_plan(tmp_path)
    plan = cfg.parent.parent.parent / "merrillfront" / "config" / "household.yaml"
    plan.write_text(household)
    return load_facts(plan, "Example brokerage")


class TestOrdinaryIncome:
    def test_household_and_owner_at_the_export_rate(self, tmp_path: Path):
        facts = _facts(tmp_path)
        fx = Decimal("0.72")
        assert ordinary_income(facts, fx, year=2026) == (Decimal("46560.00"), Decimal("48000") + Decimal("12000") / fx)
        assert ordinary_income(facts, fx, year=2026, member="example_earner") == (
            Decimal("34560.00"), Decimal("48000"))
        assert ordinary_income(facts, fx, year=2026, member="example_consultant") == (
            Decimal("12000"), Decimal("12000") / fx)

    def test_tax_free_and_investment_characters_are_not_income(self, tmp_path: Path):
        facts = _facts(tmp_path, _with_income("""
  - name: dividends_elsewhere
    member: example_earner
    amount_per_yr: 50000
    end_year: 2047
    tax_character: qualified_dividend_us
"""))
        # Only the two ordinary income streams count; the tax-free gift
        # and investment-income stream are excluded.
        assert ordinary_income(facts, Decimal("0.72"), year=2026)[1] == Decimal("48000") + Decimal("12000") / Decimal("0.72")

    def test_streams_outside_the_year_are_ignored(self, tmp_path: Path):
        facts = _facts(tmp_path, _with_income("""
  - name: old_job
    member: example_earner
    amount_per_yr: 999999
    end_year: 2025
    tax_character: employment_salary
    currency: cad
  - name: future_job
    member: example_earner
    amount_per_yr: 999999
    start_year: 2027
    end_year: 2047
    tax_character: employment_salary
    currency: cad
"""))
        assert ordinary_income(facts, Decimal("0.72"), year=2026)[1] == Decimal("48000") + Decimal("12000") / Decimal("0.72")
        assert ordinary_income(facts, Decimal("0.72"), year=2027)[1] == Decimal("1047999") + Decimal("12000") / Decimal("0.72")

    def test_usd_streams_convert_to_cad_at_the_inverse(self, tmp_path: Path):
        facts = _facts(tmp_path, _with_income("""
  - name: us_consulting
    member: example_earner
    amount_per_yr: 72000
    end_year: 2047
    tax_character: self_employment_net
    currency: usd
"""))
        usd, cad = ordinary_income(facts, Decimal("0.72"), year=2026, member="example_earner")
        assert usd == Decimal("106560.00")
        assert cad == Decimal("148000")

    def test_unclassified_character_is_loud(self, tmp_path: Path):
        facts = _facts(tmp_path, _with_income("""
  - name: mystery
    member: example_earner
    amount_per_yr: 1
    end_year: 2047
    tax_character: lottery_winnings
"""))
        with pytest.raises(FactsUnavailable, match="lottery_winnings"):
            ordinary_income(facts, Decimal("0.72"), year=2026)

    def test_uses_the_clock_year_by_default(self, tmp_path: Path):
        facts = _facts(tmp_path)
        with clock.freeze(date(2048, 1, 1)):   # every stream has ended
            assert ordinary_income(facts, Decimal("0.72")) == (Decimal("0"), Decimal("0"))

    def test_bad_currency_is_loud(self, tmp_path: Path):
        with pytest.raises(FactsUnavailable, match="neither usd nor cad"):
            _facts(tmp_path, HOUSEHOLD.replace("currency: cad", "currency: eur", 1))

    def test_owner_must_be_a_member(self, tmp_path: Path):
        with pytest.raises(FactsUnavailable, match="not a member"):
            _facts(tmp_path, HOUSEHOLD.replace("  - name: example_earner\n    birth_year: 1981\n    sex: female\n", ""))


class TestExportFx:
    def test_reads_the_cad_usd_row(self, tmp_path: Path):
        p = tmp_path / "x.positions.csv"
        p.write_text(POSITIONS_STUB)
        assert export_fx_cad_usd(p) == Decimal("0.72")

    def test_reads_it_after_the_lot_rows(self, tmp_path: Path):
        p = tmp_path / "x.positions.csv"
        p.write_text('"Symbol","Quantity"\n"VTI","10"\n\n' + POSITIONS_STUB)
        assert export_fx_cad_usd(p) == Decimal("0.72")

    def test_missing_block_is_loud(self, tmp_path: Path):
        p = tmp_path / "x.positions.csv"
        p.write_text('"Symbol","Quantity"\n"VTI","10"\n')
        with pytest.raises(FactsUnavailable, match="no FX block"):
            export_fx_cad_usd(p)

    def test_missing_cad_row_is_loud(self, tmp_path: Path):
        p = tmp_path / "x.positions.csv"
        p.write_text('"Date/Time","FromCurrency","ToCurrency","Rate"\n"20260804","EUR","USD","1.16"\n')
        with pytest.raises(FactsUnavailable, match="no CAD→USD row"):
            export_fx_cad_usd(p)

    def test_implausible_rate_is_loud(self, tmp_path: Path):
        p = tmp_path / "x.positions.csv"
        p.write_text(POSITIONS_STUB.replace("0.72", "1.39"))
        with pytest.raises(FactsUnavailable, match="not a plausible rate"):
            export_fx_cad_usd(p)


class TestCanadianEstimateUsesCadDirectly:
    def test_cad_salary_bypasses_the_fx_roundtrip(self, monkeypatch):
        from src.planner import merrillfront_tax

        requests = []
        assess = merrillfront_tax.assess_year

        def record(request):
            requests.append(request)
            return assess(request)

        monkeypatch.setattr(merrillfront_tax, "assess_year", record)
        common = dict(
            members=(EngineMember(1980, (("EmploymentSalary", Decimal("100000"), Decimal("137000")),)),
                     EngineMember(1982)),
            filing_status="married_filing_jointly", expected_salary=Decimal(0),
            standard_deduction=Decimal(0), ordinary_brackets=(),
            lt_cap_gains_brackets=(), qualified_dividends=True,
            canada_federal_brackets=(TaxBracket(Decimal(0), Decimal(100000), Decimal("0.15")),
                                     TaxBracket(Decimal(100000), None, Decimal("0.30"))),
            canada_bc_brackets=(TaxBracket(Decimal(0), None, Decimal("0.05")),),
            canada_basic_personal=Decimal("16000"), canada_bc_basic_personal=Decimal("13000"),
        )
        via_usd = PortfolioTaxProfile(canada_salary=Decimal("100000"), **common)
        in_cad = PortfolioTaxProfile(canada_salary=Decimal("0"),
                                     canada_salary_cad=Decimal("137000"), **common)
        kw = dict(total_cap_gains=Decimal("50000"), projected_dividends=Decimal("0"),
                  realized_losses=Decimal("0"))
        a = estimate_canadian_tax(via_usd, fx_usd_cad=Decimal("1.37"), **kw)
        b = estimate_canadian_tax(in_cad, fx_usd_cad=Decimal("1.37"), **kw)
        assert a["total_tax"] == b["total_tax"] > 0
        # The request uses declared CAD income even at a different quote.
        # The common-unit engine still converts statutory schedules at that quote.
        estimate_canadian_tax(in_cad, fx_usd_cad=Decimal("9.99"), **kw)
        assert len({r["usd_per_cad"] for r in requests}) == 2
        for request in requests:
            assert ["EmploymentSalary", Decimal("137000")] in request["people"][0]["canada"]


class TestLiveCheckout:
    def test_profile_incomes_are_the_plans(self, live_bundle):
        """The live profile equals what the plan's streams say at the newest
        export's FX (skips without the sibling checkout)."""
        facts = live_bundle.config.facts
        profile = live_bundle.tax_profile
        fx = profile.income_fx_cad_usd
        assert Decimal("0.6") < fx < Decimal("0.9")
        assert ordinary_income(facts, fx)[0] == profile.expected_salary
        assert ordinary_income(facts, fx, member=facts.owner)[1] == profile.canada_salary_cad


@pytest.fixture(autouse=True)
def installed_test_resources(tmp_path, monkeypatch):
    monkeypatch.setenv('MERRILLFRONT_APP_ROOT', str(tmp_path/'merrillfront'))
    monkeypatch.delenv('MERRILLFRONT_PLAN', raising=False)
