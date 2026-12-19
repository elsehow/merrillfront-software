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

import pytest

from src.planner.facts import FactsUnavailable, load_brackets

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
        assert b.year == 2026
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
    def test_the_year_and_the_standard_deduction_are_read(self, tmp_path: Path):
        tax = write_bracket_files(tmp_path, 2026)
        b = load_brackets(tax, "married_filing_jointly", date(2026, 6, 1))
        assert b.year == 2026
        assert b.us_standard_deduction == Decimal("30000")


class TestLiveCheckout:
    """What the sibling checkout actually says (skips without it)."""

    def test_2026_schedule_is_what_merrillfront_cites(self, live_bundle):
        facts = live_bundle.config.facts
        b = load_brackets(facts.tax_data_dir, "married_filing_jointly", date(2026, 9, 2))
        assert b.year == 2026
        assert b.us_standard_deduction == Decimal("32200")         # Rev. Proc. 2025-32
        assert (facts.tax_data_dir / "PROVENANCE.toml").exists()
