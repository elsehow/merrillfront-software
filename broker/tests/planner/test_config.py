"""Tests for YAML config loading."""

from decimal import Decimal
from pathlib import Path

import pytest

from src.planner.facts import FactsUnavailable
from src.planner.config import (
    Config,
    ConfigBundle,
    Equivalents,
    SymbolMapping,
    TaxRates,
    _dec,
    load_all,
    load_config,
    load_equivalents,
    load_symbol_mapping,
)


class TestLoadConfig:
    """Tests for load_config function."""

    def test_loads_allocations(self, tmp_path: Path):
        """config loads target allocations as dict[str, Decimal]."""
        config_yaml = tmp_path / "config.yaml"
        config_yaml.write_text("""
allocations:
  aggressive:
    US: 0.60
    INTL: 0.30
    BOND: 0.10
  conservative:
    US: 0.40
    INTL: 0.20
    BOND: 0.40

eligible_funds: [VTI]

tax_rates:
  short_term: 0.37
  long_term: 0.20
""")
        config = load_config(config_yaml)

        assert "aggressive" in config.allocations
        assert "conservative" in config.allocations
        assert config.allocations["aggressive"]["US"] == Decimal("0.60")
        assert config.allocations["aggressive"]["INTL"] == Decimal("0.30")
        assert config.allocations["aggressive"]["BOND"] == Decimal("0.10")
        assert config.allocations["conservative"]["BOND"] == Decimal("0.40")

    @pytest.mark.parametrize("setting, expected", [
        ("", None), ("allowed_swap_funds: []", ()),
        ("allowed_swap_funds: [ALT]", ("ALT",)),
    ])
    def test_optional_swap_purchase_list(self, tmp_path, setting, expected):
        path = tmp_path / "config.yaml"
        path.write_text("eligible_funds: [CORE]\ntax_rates: {short_term: 0.2, long_term: 0.1}\n" + setting)
        assert load_config(path).allowed_swap_funds == expected

    def test_loads_default_allocation(self, tmp_path: Path):
        """config identifies default allocation name."""
        config_yaml = tmp_path / "config.yaml"
        config_yaml.write_text("""
allocations:
  balanced:
    US: 0.50
    INTL: 0.30
    BOND: 0.20

default_allocation: balanced
eligible_funds: [VTI]

tax_rates:
  short_term: 0.37
  long_term: 0.20
""")
        config = load_config(config_yaml)

        assert config.default_allocation == "balanced"

    def test_loads_tax_rates(self, tmp_path: Path):
        """config loads short_term and long_term tax rates."""
        config_yaml = tmp_path / "config.yaml"
        config_yaml.write_text("""
allocations:
  default:
    US: 0.60

eligible_funds: [VTI]

tax_rates:
  short_term: 0.37
  long_term: 0.20
""")
        config = load_config(config_yaml)

        assert isinstance(config.tax_rates, TaxRates)
        assert config.tax_rates.short_term == Decimal("0.37")
        assert config.tax_rates.long_term == Decimal("0.20")


class TestLoadSymbolMapping:
    """Tests for load_symbol_mapping function."""

    def test_loads_fund_exposure(self, tmp_path: Path):
        """mapping.get_exposure("VT") returns asset class dict."""
        mapping_yaml = tmp_path / "symbol_mapping.yaml"
        mapping_yaml.write_text("""
VT:
  US: 0.60
  INTL: 0.40

VTI:
  US: 1.0

VXUS:
  INTL: 1.0

_default_stock:
  US: 1.0
""")
        mapping = load_symbol_mapping(mapping_yaml)

        exposure = mapping.get_exposure("VT")
        assert exposure["US"] == Decimal("0.60")
        assert exposure["INTL"] == Decimal("0.40")

    def test_uses_default_for_unknown_stock(self, tmp_path: Path):
        """mapping.get_exposure("AAPL") uses _default_stock."""
        mapping_yaml = tmp_path / "symbol_mapping.yaml"
        mapping_yaml.write_text("""
VTI:
  US: 1.0

_default_stock:
  US: 1.0
""")
        mapping = load_symbol_mapping(mapping_yaml)

        # AAPL is not in the mapping, so it should use _default_stock
        exposure = mapping.get_exposure("AAPL")
        assert exposure["US"] == Decimal("1.0")

    def test_symbols_property(self, tmp_path: Path):
        """mapping.symbols returns set of mapped symbols."""
        mapping_yaml = tmp_path / "symbol_mapping.yaml"
        mapping_yaml.write_text("""
VTI:
  US: 1.0
VT:
  US: 0.6
  INTL: 0.4
VXUS:
  INTL: 1.0

_default_stock:
  US: 1.0
""")
        mapping = load_symbol_mapping(mapping_yaml)
        assert mapping.symbols == {"VTI", "VT", "VXUS"}

    def test_contains_operator(self, tmp_path: Path):
        """'symbol in mapping' checks if symbol is mapped."""
        mapping_yaml = tmp_path / "symbol_mapping.yaml"
        mapping_yaml.write_text("""
VTI:
  US: 1.0

_default_stock:
  US: 1.0
""")
        mapping = load_symbol_mapping(mapping_yaml)
        assert "VTI" in mapping
        assert "AAPL" not in mapping


class TestLoadEquivalents:
    """Tests for load_equivalents function."""

    def test_loads_equivalent_pairs(self, tmp_path: Path):
        """equivalents.are_equivalent("VTI", "ITOT") returns True."""
        equivalents_yaml = tmp_path / "equivalents.yaml"
        equivalents_yaml.write_text("""
equivalents:
  VTI: ITOT
  VXUS: IXUS
  BND: AGG
""")
        equivalents = load_equivalents(equivalents_yaml)

        assert equivalents.are_equivalent("VTI", "ITOT") is True
        assert equivalents.are_equivalent("ITOT", "VTI") is True
        # VTI and VXUS are different pairs
        assert equivalents.are_equivalent("VTI", "VXUS") is False

    def test_equivalence_is_symmetric(self, tmp_path: Path):
        """are_equivalent works both directions."""
        equivalents_yaml = tmp_path / "equivalents.yaml"
        equivalents_yaml.write_text("""
equivalents:
  VTI: ITOT
""")
        equivalents = load_equivalents(equivalents_yaml)

        assert equivalents.are_equivalent("VTI", "ITOT") is True
        assert equivalents.are_equivalent("ITOT", "VTI") is True


MINIMAL_CONFIG = """
allocations:
  test:
    US: 1.0
default_allocation: test
eligible_funds: [VTI]
tolerance: 0.01
expense_ratios:
  VTI: 0.0003
tax_rates:
  short_term: 0.32
  long_term: 0.24
"""

# Independently invented mixed-currency schema case: two earners, a retired
# family member, and distinct small tax banks. No imported household values.
HOUSEHOLD = """
evaluation_date: 2026-08-04
members:
  - name: example_earner
    birth_year: 1981
    sex: female
  - name: example_consultant
    birth_year: 1986
    sex: male
  - name: example_retiree
    birth_year: 1955
    sex: female
income:
  - name: local_pay
    member: example_earner
    amount_per_yr: 48000
    end_year: 2047
    tax_character: employment_salary
    currency: cad
  - name: consulting
    member: example_consultant
    amount_per_yr: 12000
    end_year: 2047
    tax_character: self_employment_net
    currency: usd
  - name: gift
    member: example_retiree
    amount_per_yr: 600
    end_year: 2026
    tax_character: tax_free
    currency: usd
ca_net_capital_loss_carryforward:
  example_earner: 1200.00
  example_consultant: 300.00
  example_retiree: 0.00
us_capital_loss_carryover:
  short_term: 250.0
  long_term: 750.0
  as_of_year: 2025
accounts:
  - name: Example brokerage
    owner: example_earner
    type: taxable
    lots_file: lots/ibkr_taxable/2026-07-31.positions.csv
"""


# Minimal merrillfront-shaped data/tax files (the real ones carry more keys;
# only these are read). Thresholds deliberately unlike any real year.
BRACKETS_US = """
base_year: {year}
filing_status: mfj
standard_deduction: 30000
brackets:
  - {{threshold: 0, marginal_rate: 0.10}}
  - {{threshold: 20000, marginal_rate: 0.12}}
  - {{threshold: 90000, marginal_rate: 0.22}}
ltcg_brackets:
  - {{threshold: 0, marginal_rate: 0.00}}
  - {{threshold: 90000, marginal_rate: 0.15}}
"""
BRACKETS_US_SINGLE = BRACKETS_US.replace("filing_status: mfj", "filing_status: single")
BRACKETS_CA = """
base_year: {year}
jurisdiction: ca_federal
brackets:
  - {{threshold: 0, marginal_rate: 0.14}}
  - {{threshold: 50000, marginal_rate: 0.205}}
  - {{threshold: 100000, marginal_rate: 0.26}}
basic_personal_amount:
  max: 16000
  min: 14000
  phaseout_start: 100000
  phaseout_end: 200000
capital_gains_inclusion_rate: 0.50
"""
BRACKETS_BC = """
base_year: {year}
jurisdiction: bc_provincial
brackets:
  - {{threshold: 0, marginal_rate: 0.056}}
  - {{threshold: 50000, marginal_rate: 0.077}}
basic_personal_amount: 13000
"""

MINIMAL_TAX_PROFILE = """
filing_status: married_filing_jointly
qualified_dividends: true
"""

# A positions export reduced to what the facts layer reads of it: the FX
# block (the loader never sees this file in these tests).
POSITIONS_STUB = (
    '"Date/Time","FromCurrency","ToCurrency","Rate"\n'
    '"20260804","EUR","USD","1.16"\n'
    '"20260804","CAD","USD","0.72"\n'
)


def write_bracket_files(root: Path, year: int = 2026, *, single: bool = False,
                        ca: str = BRACKETS_CA, bc: str | None = BRACKETS_BC) -> Path:
    """merrillfront's data/tax/ for one year under ``root``."""
    tax = root / "data" / "tax"
    for d in ("us", "ca", "bc"):
        (tax / d).mkdir(parents=True, exist_ok=True)
    (tax / "us" / f"brackets_{year}.yaml").write_text(BRACKETS_US.format(year=year))
    if single:
        (tax / "us" / f"brackets_single_{year}.yaml").write_text(
            BRACKETS_US_SINGLE.format(year=year))
    (tax / "ca" / f"brackets_{year}.yaml").write_text(ca.format(year=year))
    if bc is not None:
        (tax / "bc" / f"brackets_{year}.yaml").write_text(bc.format(year=year))
    return tax


def _sibling_plan(tmp_path: Path, dates=("2026-07-31", "2026-08-04"),
                  tax_profile: str | None = MINIMAL_TAX_PROFILE) -> Path:
    """A merrillfront-shaped checkout next to a config dir: plan, dated
    export pairs, and one year of bracket files."""
    root = tmp_path / "merrillfront"
    plan_dir = root / "config"
    exports = plan_dir / "lots" / "ibkr_taxable"
    exports.mkdir(parents=True)
    (plan_dir / "household.yaml").write_text(HOUSEHOLD)
    for d in dates:
        (exports / f"{d}.positions.csv").write_text(POSITIONS_STUB)
        (exports / f"{d}.realized_ytd.csv").write_text("")
    write_bracket_files(root)
    cfg_dir = tmp_path / "ibkr" / "config"
    cfg_dir.mkdir(parents=True)
    (cfg_dir / "config.yaml").write_text(MINIMAL_CONFIG + """
facts:
  household_plan: ../../merrillfront/config/household.yaml
  account: Example brokerage
""")
    if tax_profile is not None:
        (cfg_dir / "tax_profile.yaml").write_text(tax_profile)
    return cfg_dir / "config.yaml"


class TestConfigFacts:
    """The observed facts come from merrillfront's plan, never from here."""

    def test_reads_pinned_report_and_banks_from_the_plan(self, tmp_path: Path):
        config = load_config(_sibling_plan(tmp_path))
        assert config.facts is not None
        assert config.facts.owner == "example_earner"
        # A newer unselected file cannot change either application's snapshot.
        assert config.data_paths["positions"].endswith("2026-07-31.positions.csv")
        assert config.data_paths["realized"].endswith("2026-07-31.realized_ytd.csv")
        assert config.canada_net_capital_loss_cad == Decimal("1200.00")
        assert config.loss_carryforward_st == Decimal("250.0")
        assert config.loss_carryforward_lt == Decimal("750.0")
        assert config.loss_carryforward_as_of_year == 2025
        assert config.facts.notices_dir.name == "cra_notices"

    def test_incomplete_selected_report_is_loud(self, tmp_path: Path):
        path = _sibling_plan(tmp_path)
        exports = tmp_path / "merrillfront" / "config" / "lots" / "ibkr_taxable"
        (exports / "2026-07-31.realized_ytd.csv").unlink()
        with pytest.raises(FactsUnavailable, match="realized_ytd"):
            load_config(path)

    def test_missing_plan_is_loud(self, tmp_path: Path):
        path = _sibling_plan(tmp_path)
        (tmp_path / "merrillfront" / "config" / "household.yaml").unlink()
        with pytest.raises(FactsUnavailable, match="household plan not found"):
            load_config(path)

    def test_owner_without_a_stated_bank_is_loud(self, tmp_path: Path):
        path = _sibling_plan(tmp_path)
        plan = tmp_path / "merrillfront" / "config" / "household.yaml"
        plan.write_text(HOUSEHOLD.replace("  example_earner: 1200.00\n", ""))
        with pytest.raises(FactsUnavailable, match="no entry for 'example_earner'"):
            load_config(path)

    @pytest.mark.parametrize("moved", [
        "data_paths:\n  positions: x.csv\n  realized: y.csv\n",
        "loss_carryforward:\n  short_term: 0\n",
        "canada:\n  net_capital_loss_balance_cad: 1\n",
    ])
    def test_moved_keys_are_rejected(self, tmp_path: Path, moved: str):
        config_file = tmp_path / "config.yaml"
        config_file.write_text(MINIMAL_CONFIG + moved)
        with pytest.raises(ValueError, match="moved to merrillfront"):
            load_config(config_file)

    def test_without_facts_is_allowed_for_fixtures(self, tmp_path: Path):
        config_file = tmp_path / "config.yaml"
        config_file.write_text(MINIMAL_CONFIG)
        config = load_config(config_file)
        assert config.facts is None
        assert config.data_paths is None
        assert config.canada_net_capital_loss_cad == Decimal("0")


class TestDecHelper:
    """Tests for _dec Decimal conversion helper."""

    def test_converts_int(self):
        assert _dec(42) == Decimal("42")

    def test_converts_float(self):
        assert _dec(0.01) == Decimal("0.01")

    def test_converts_string(self):
        assert _dec("0.001") == Decimal("0.001")

    def test_none_uses_default(self):
        assert _dec(None, 0.05) == Decimal("0.05")

    def test_none_default_zero(self):
        assert _dec(None) == Decimal("0")


class TestConfigBundle:
    """Tests for ConfigBundle and load_all."""

    @staticmethod
    def _bundle_dir(tmp_path: Path) -> Path:
        cfg_dir = _sibling_plan(tmp_path).parent
        (cfg_dir / "symbol_mapping.yaml").write_text(
            "VTI:\n  US: 1.0\n_default_stock:\n  US: 1.0\n"
        )
        (cfg_dir / "equivalents.yaml").write_text("equivalents:\n  VTI: ITOT\n")
        return cfg_dir

    def test_load_all_returns_bundle(self, tmp_path: Path):
        """load_all loads the config files into a frozen bundle, with the
        tax profile's statutory tables read from the sibling checkout."""
        bundle = load_all(self._bundle_dir(tmp_path))

        assert isinstance(bundle, ConfigBundle)
        assert isinstance(bundle.config, Config)
        assert isinstance(bundle.mapping, SymbolMapping)
        assert isinstance(bundle.equivalents, Equivalents)
        assert bundle.config.default_allocation == "test"
        assert "VTI" in bundle.mapping
        assert bundle.equivalents.are_equivalent("VTI", "ITOT")
        assert bundle.tax_profile.brackets_year == 2026
        assert bundle.tax_profile.standard_deduction == Decimal("30000")
        # Incomes from the plan at the export's CAD→USD 0.72: household
        # C$48K + US$12K; the owner has C$48K; the tax-free gift is ignored.
        assert bundle.tax_profile.expected_salary == Decimal("46560.00")
        assert bundle.tax_profile.canada_salary_cad == Decimal("48000")
        assert bundle.tax_profile.canada_salary == Decimal("34560.00")
        assert bundle.tax_profile.income_fx_cad_usd == Decimal("0.72")
        assert [b.rate for b in bundle.tax_profile.canada_federal_brackets] == [
            Decimal("0.14"), Decimal("0.205"), Decimal("0.26")]

    def test_bundle_is_frozen(self, tmp_path: Path):
        """ConfigBundle is immutable."""
        bundle = load_all(self._bundle_dir(tmp_path))
        with pytest.raises(AttributeError):
            bundle.config = None  # type: ignore[misc]

    def test_load_all_without_facts_is_loud(self, tmp_path: Path):
        """No facts block → no brackets → no bundle. Never a silent default."""
        cfg_dir = self._bundle_dir(tmp_path)
        (cfg_dir / "config.yaml").write_text(MINIMAL_CONFIG)
        with pytest.raises(FactsUnavailable, match="no `facts:` block"):
            load_all(cfg_dir)

    @pytest.mark.parametrize("moved", [
        "expected_salary: 300000",
        "canada_salary: 160000",
        "standard_deduction: 31400",
        "us_ordinary_brackets:\n  - [0, 23850, 0.10]",
        "canada_federal_brackets:\n  - [0, 57375, 0.15]",
        "canada_basic_personal_amount: 16129",
    ])
    def test_bracket_keys_in_tax_profile_are_rejected(self, tmp_path: Path, moved: str):
        """A table typed back into tax_profile.yaml is a second copy that
        will drift — exactly what the move ended."""
        cfg_dir = self._bundle_dir(tmp_path)
        (cfg_dir / "tax_profile.yaml").write_text(MINIMAL_TAX_PROFILE + moved + "\n")
        with pytest.raises(ValueError, match="moved to merrillfront's"):
            load_all(cfg_dir)


class TestConfigValidation:
    """Tests for config validation on load."""

    def test_missing_tax_rates_raises(self, tmp_path: Path):
        config_file = tmp_path / "config.yaml"
        config_file.write_text("""
allocations:
  test:
    US: 1.0
eligible_funds: [VTI]
""")
        with pytest.raises(ValueError, match="tax_rates"):
            load_config(config_file)

    def test_bad_default_allocation_raises(self, tmp_path: Path):
        config_file = tmp_path / "config.yaml"
        config_file.write_text("""
allocations:
  balanced:
    US: 1.0
default_allocation: nonexistent
eligible_funds: [VTI]
tax_rates:
  short_term: 0.37
  long_term: 0.20
""")
        with pytest.raises(ValueError, match="nonexistent"):
            load_config(config_file)

    def test_empty_eligible_funds_raises(self, tmp_path: Path):
        config_file = tmp_path / "config.yaml"
        config_file.write_text("""
allocations:
  test:
    US: 1.0
eligible_funds: []
tax_rates:
  short_term: 0.37
  long_term: 0.20
""")
        with pytest.raises(ValueError, match="eligible_fund"):
            load_config(config_file)

    def test_no_eligible_funds_key_raises(self, tmp_path: Path):
        config_file = tmp_path / "config.yaml"
        config_file.write_text("""
allocations:
  test:
    US: 1.0
tax_rates:
  short_term: 0.37
  long_term: 0.20
""")
        with pytest.raises(ValueError, match="eligible_fund"):
            load_config(config_file)


def test_retired_simplification_bonus_cannot_be_reenabled(tmp_path):
    config = tmp_path / 'config.yaml'
    config.write_text("allocations: {test: {US: 1}}\ndefault_allocation: test\neligible_funds: [VTI]\ntax_rates: {short_term: .3, long_term: .15}\nsimplification_value_per_symbol: 150\n")
    with pytest.raises(ValueError, match='simplification_value_per_symbol is retired'):
        load_config(config)
    config.write_text(config.read_text().replace('150', '0'))
    assert load_config(config).simplification_value_per_symbol == 0


def test_owner_position_hassle_value_loads(tmp_path):
    config = tmp_path / 'config.yaml'
    config.write_text("allocations: {test: {US: 1}}\ndefault_allocation: test\neligible_funds: [VTI]\ntax_rates: {short_term: .3, long_term: .15}\nposition_hassle_usd: 50\n")
    assert load_config(config).position_hassle_usd == 50


@pytest.fixture(autouse=True)
def installed_test_resources(tmp_path, monkeypatch):
    monkeypatch.setenv('MERRILLFRONT_APP_ROOT', str(tmp_path/'merrillfront'))
    monkeypatch.delenv('MERRILLFRONT_PLAN', raising=False)
