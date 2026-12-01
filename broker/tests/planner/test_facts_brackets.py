"""The statutory bracket tables are merrillfront's; this tool only reads them.

Until 2026-09-02 tax_profile.yaml carried its own copies: the 2025 IRS
schedule labelled 2026, a 15% CRA first bracket a year after it fell to 14%,
and two federal thresholds matching no year at all. merrillfront vendors the
same tables with citations (data/tax/PROVENANCE.toml) and compiles them in.
This suite pins how this tool picks a year, what it refuses to guess, and
that the live checkout reads as the 2026 schedule.
"""

from datetime import date
from decimal import Decimal
from pathlib import Path
from src.planner.runtime import config_dir

import pytest

from src.planner.facts import FactsUnavailable, load_brackets
from src.planner.tax import PortfolioTaxProfile, brackets_from_thresholds

from .test_config import BRACKETS_BC, BRACKETS_CA, write_bracket_files


class TestYearSelection:
    def test_newest_year_at_or_before_today(self, tmp_path: Path):
        write_bracket_files(tmp_path, 2025)
        tax = write_bracket_files(tmp_path, 2026)
        assert load_brackets(tax, "married_filing_jointly", date(2026, 9, 2)).year == 2026
        assert load_brackets(tax, "married_filing_jointly", date(2025, 12, 31)).year == 2025

    def test_a_future_year_on_disk_is_not_used_early(self, tmp_path: Path):
        write_bracket_files(tmp_path, 2026)
        tax = write_bracket_files(tmp_path, 2027)
        assert load_brackets(tax, "married_filing_jointly", date(2026, 12, 15)).year == 2026

    def test_no_year_at_or_before_today_is_loud(self, tmp_path: Path):
        tax = write_bracket_files(tmp_path, 2027)
        with pytest.raises(FactsUnavailable, match="at or before 2026"):
            load_brackets(tax, "married_filing_jointly", date(2026, 1, 1))

    def test_uses_the_clock_when_today_is_omitted(self, tmp_path: Path):
        from src.planner import clock
        write_bracket_files(tmp_path, 2025)
        tax = write_bracket_files(tmp_path, 2026)
        with clock.freeze(date(2025, 6, 1)):
            assert load_brackets(tax, "married_filing_jointly").year == 2025


class TestRefusals:
    """A partial or inconsistent year is an error, never a blend."""

    def test_year_missing_for_one_jurisdiction(self, tmp_path: Path):
        tax = write_bracket_files(tmp_path, 2026, bc=None)
        with pytest.raises(FactsUnavailable, match="bc/brackets_2026.yaml: missing"):
            load_brackets(tax, "married_filing_jointly", date(2026, 6, 1))

    def test_base_year_must_match_the_filename(self, tmp_path: Path):
        tax = write_bracket_files(tmp_path, 2026)
        (tax / "ca" / "brackets_2026.yaml").write_text(BRACKETS_CA.format(year=2025))
        with pytest.raises(FactsUnavailable, match="base_year 2025 does not match"):
            load_brackets(tax, "married_filing_jointly", date(2026, 6, 1))

    def test_filing_status_picks_the_file(self, tmp_path: Path):
        tax = write_bracket_files(tmp_path, 2026, single=True)
        b = load_brackets(tax, "single", date(2026, 6, 1))
        assert b.sources[0].name == "brackets_single_2026.yaml"
        with pytest.raises(FactsUnavailable, match="no merrillfront bracket file"):
            load_brackets(tax, "head_of_household", date(2026, 6, 1))

    def test_single_file_absent_is_loud(self, tmp_path: Path):
        tax = write_bracket_files(tmp_path, 2026)
        with pytest.raises(FactsUnavailable, match="brackets_single_2026.yaml: missing"):
            load_brackets(tax, "single", date(2026, 6, 1))

    def test_inclusion_rate_change_upstream_trips(self, tmp_path: Path):
        """Changed statutory data requires a matching rebuilt Rust engine."""
        tax = write_bracket_files(
            tmp_path, 2026,
            ca=BRACKETS_CA.replace("capital_gains_inclusion_rate: 0.50",
                                   "capital_gains_inclusion_rate: 0.6667"))
        with pytest.raises(FactsUnavailable, match="rebuild Merrillfront"):
            load_brackets(tax, "married_filing_jointly", date(2026, 6, 1))

    def test_malformed_thresholds(self, tmp_path: Path):
        tax = write_bracket_files(
            tmp_path, 2026,
            bc=BRACKETS_BC.replace("threshold: 50000", "threshold: 0"))
        with pytest.raises(FactsUnavailable, match="thresholds must ascend"):
            load_brackets(tax, "married_filing_jointly", date(2026, 6, 1))


class TestShape:
    def test_thresholds_become_floor_ceiling_rate(self, tmp_path: Path):
        tax = write_bracket_files(tmp_path, 2026)
        b = load_brackets(tax, "married_filing_jointly", date(2026, 6, 1))
        rows = brackets_from_thresholds(b.us_ordinary)
        assert [(r.floor, r.ceiling, r.rate) for r in rows] == [
            (Decimal("0"), Decimal("20000"), Decimal("0.10")),
            (Decimal("20000"), Decimal("90000"), Decimal("0.12")),
            (Decimal("90000"), None, Decimal("0.22")),
        ]
        assert b.us_standard_deduction == Decimal("30000")
        assert b.ca_inclusion_rate == Decimal("0.50")
        assert (b.ca_bpa_max, b.ca_bpa_min) == (Decimal("16000"), Decimal("14000"))
        assert b.bc_bpa == Decimal("13000")

    def test_ca_bpa_phases_down_linearly(self):
        """ITA §118(1.1): full BPA to phaseout_start, minimum from
        phaseout_end, linear between."""
        p = PortfolioTaxProfile(
            filing_status="married_filing_jointly",
            expected_salary=Decimal(0), standard_deduction=Decimal(0),
            ordinary_brackets=(), lt_cap_gains_brackets=(),
            qualified_dividends=True, canada_salary=Decimal(0),
            canada_federal_brackets=(), canada_bc_brackets=(),
            canada_basic_personal=Decimal("16000"),
            canada_bc_basic_personal=Decimal("13000"),
            canada_basic_personal_min=Decimal("14000"),
            canada_bpa_phaseout_start=Decimal("100000"),
            canada_bpa_phaseout_end=Decimal("200000"),
        )
        assert p.canada_basic_personal_at(Decimal("50000")) == Decimal("16000")
        assert p.canada_basic_personal_at(Decimal("100000")) == Decimal("16000")
        assert p.canada_basic_personal_at(Decimal("150000")) == Decimal("15000")
        assert p.canada_basic_personal_at(Decimal("200000")) == Decimal("14000")
        assert p.canada_basic_personal_at(Decimal("900000")) == Decimal("14000")

    def test_flat_bpa_when_no_phaseout_given(self):
        p = PortfolioTaxProfile(
            filing_status="single", expected_salary=Decimal(0),
            standard_deduction=Decimal(0), ordinary_brackets=(),
            lt_cap_gains_brackets=(), qualified_dividends=True,
            canada_salary=Decimal(0), canada_federal_brackets=(),
            canada_bc_brackets=(), canada_basic_personal=Decimal("16129"),
            canada_bc_basic_personal=Decimal("12580"),
        )
        assert p.canada_basic_personal_at(Decimal("999999")) == Decimal("16129")


class TestLiveCheckout:
    """What the sibling checkout actually says (skips without it)."""

    def test_2026_schedule_is_what_merrillfront_cites(self, live_bundle):
        facts = live_bundle.config.facts
        b = load_brackets(facts.tax_data_dir, "married_filing_jointly", date(2026, 9, 2))
        assert b.year == 2026
        assert b.us_standard_deduction == Decimal("32200")         # Rev. Proc. 2025-32
        assert b.us_ordinary[1] == (Decimal("24800"), Decimal("0.12"))
        assert b.us_ltcg[1] == (Decimal("98900"), Decimal("0.15"))
        assert b.ca_federal[0] == (Decimal("0"), Decimal("0.140"))  # post-Budget-2025
        assert b.ca_federal[3] == (Decimal("181440"), Decimal("0.290"))
        assert b.bc[0] == (Decimal("0"), Decimal("0.0560"))         # BC Budget 2026
        assert (b.ca_bpa_max, b.ca_bpa_min) == (Decimal("16452"), Decimal("14829"))
        assert b.bc_bpa == Decimal("13216")
        assert b.ca_inclusion_rate == Decimal("0.50")
        assert (facts.tax_data_dir / "PROVENANCE.toml").exists()

    def test_engine_profile_reads_the_same_deduction(self, live_bundle):
        from src.planner.tax_engine import load_tax_profile
        facts = live_bundle.config.facts
        engine_profile = load_tax_profile(config_dir() / "tax_profile.yaml", facts)
        assert engine_profile.brackets_year == live_bundle.tax_profile.brackets_year
        assert Decimal(str(engine_profile.standard_deduction)) == live_bundle.tax_profile.standard_deduction
