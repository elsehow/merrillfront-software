"""Independent counterexamples from the September 2026 financial review."""

from dataclasses import replace
from datetime import date
from decimal import Decimal as D

import pytest

from src.planner.allocation import compute_allocation_view
from src.planner.config import FutureCashNeed, SymbolMapping
from src.planner.dashboard_data import compute_dividend_view
from src.planner.loader import ParseError, load_portfolio
from src.planner.optimizer.stages import compute_tax_position
from src.planner.tax import EngineMember, estimate_annual_tax, estimate_canadian_tax, tax_on_income
from src.planner.types import Cash, DividendPayment, Portfolio, TaxLot
from tests.planner.test_tax import TestEstimateAnnualTax as ProfileFixture


@pytest.fixture
def profile():
    return replace(ProfileFixture()._profile(), niit_threshold=D(250000))


def annual(profile, st=0, lt=0, dividends=0, **kwargs):
    return estimate_annual_tax(profile, D(st), D(lt), D(dividends), D(0), **kwargs)


@pytest.mark.parametrize("st,lt", [(10000, -10000), (-10000, 10000)])
def test_offsetting_gain_characters_create_neither_tax_nor_loss_asset(profile, st, lt):
    result = annual(profile, st, lt)
    assert result["us_tax"] == annual(profile)["us_tax"]
    assert result["loss_carryforward"] == 0


def test_carryforward_nets_with_its_own_character_first(profile):
    result = annual(profile, st=10000, lt=10000, carryforward_lt=D(10000))
    assert result["lt_income"] == 0
    # The engine uses the enacted $32,200 joint deduction, not the fixture's
    # obsolete $31,400 search deduction.
    assert result["ordinary_income"] == D(277800)


def test_loss_deduction_preserves_remaining_character(profile):
    result = annual(profile, st=-1000, lt=-9000)
    assert result["loss_carryforward_st"] == 0
    assert result["loss_carryforward_lt"] == 7000


def test_niit_uses_magi_before_standard_deduction(profile):
    profile = replace(profile, members=(
        EngineMember(1980, (("EmploymentSalary", D(120000), D(120000)),)),
        EngineMember(1982, (("EmploymentSalary", D(120000), D(120000)),))))
    result = annual(profile, lt=20000)
    assert result["magi"] == 260000
    assert result["niit"] == D(380)
    assert result["us_tax"] == result["ordinary_tax"] + result["lt_tax"] + D(380)


def test_no_salary_weighted_foreign_credit(profile):
    base = annual(profile, ca_net_gains_cad=D(0))
    gain = annual(profile, lt=10000, ca_net_gains_cad=D(0))
    assert base["ca_tax"] == gain["ca_tax"]
    assert gain["us_tax"] > base["us_tax"]
    assert gain["total_tax"] is gain["ftc"] is gain["ca_topup"] is None


def test_bpa_credit_phaseout_uses_net_income_before_loss_bank(profile):
    # At par, use interest to isolate the federal BPA from payroll credits.
    # C$400k gain contributes C$200k to net income before the allowable
    # loss bank, so the enacted BPA reaches its C$14,829 minimum.
    profile = replace(profile, members=(
        EngineMember(1980, (("OrdinaryInterest", D(100000), D(100000)),)),
        EngineMember(1982)))
    result = estimate_canadian_tax(profile, D(400000), D(0), D(0), D(200000),
                                  fx_usd_cad=D(1))
    # C$100k taxable: 58,523 × .14 + 41,477 × .205, rounded down,
    # less 14,829 × .14 = 14,619.94.
    assert result['federal_tax'] == D('14619.94')


def book(cash=100000):
    lots = tuple(TaxLot(s, D(500), D(50000), date(2020, 1, 1), D(100), date(2020, 1, 1))
                 for s in ("VTI", "VGSH"))
    return Portfolio(lots, Cash("USD", D(cash)), (), (), date(2026, 9, 3))


def test_cash_has_no_embedded_gain():
    assert book().gain_ratio == 0


def test_allocation_includes_cash_on_the_same_basis_as_target_dollars():
    mapping = SymbolMapping({"VTI": {"US": D(1)}, "VGSH": {"Bonds": D(1)}}, {}, True)
    rows = compute_allocation_view(book(), mapping, {"US": D('.5'), "Bonds": D('.5')})
    assert rows["US"].actual_pct == rows["Bonds"].actual_pct == D('.25')
    assert rows["Cash"].actual_pct == D('.5')
    for row in rows.values():
        assert row.diff_dollars == row.diff_pct * book().total_value


def test_realized_holding_period_survives_ingestion(tmp_path):
    path = tmp_path / 'realized.csv'
    path.write_text('Symbol,TradeDate,Quantity,FifoPnlRealized,CostBasis,OpenDateTime,HoldingPeriodDateTime\nVTI,20260903,-100,10000,10000,20260601,20240101\n')
    positions = tmp_path / 'positions.csv'
    positions.write_text('CurrencyPrimary,EndingCash\nUSD,0\n')
    trades = load_portfolio(positions, path).realized_trades
    assert trades[0].open_date == date(2026, 6, 1)
    assert trades[0].is_long_term()


def test_foreign_security_is_rejected_instead_of_misvalued(tmp_path):
    path = tmp_path / 'positions.csv'
    path.write_text('CurrencyPrimary,EndingCash\nUSD,0\nSymbol,Quantity,MarkPrice,CostBasisMoney,OpenDateTime,HoldingPeriodDateTime,CurrencyPrimary,FXRateToBase\nXIC,100,100,8000,20240101,20240101,CAD,.75\n')
    realized = tmp_path / 'realized.csv'
    realized.write_text('Symbol,TradeDate,Quantity,FifoPnlRealized,CostBasis,OpenDateTime\n')
    with pytest.raises(ParseError, match='CAD'):
        load_portfolio(path, realized)


def test_unknown_distributions_are_not_automatically_qualified():
    portfolio = replace(book(), dividends=(
        DividendPayment('VGSH', date(2026, 7, 1), D(1000), D(1)),
        DividendPayment('VTI', date(2026, 7, 1), D(1000), D(1), 'qualified'),
    ))
    view = compute_dividend_view(portfolio)
    assert view.projected_qualified == view.projected_eoy / 2
    assert view.unclassified == view.projected_eoy / 2


def test_future_cash_needs_use_cash_and_dated_inflows_before_sales():
    from datetime import timedelta
    from .test_optimizer import _config
    from src.planner import clock
    day = clock.today()
    cfg = replace(_config(), min_cash_reserve=D(1000),
                  future_cash_needs=(FutureCashNeed('already paid', D(100000), day - timedelta(days=1)),
                                     FutureCashNeed('later', D(6000), day + timedelta(days=3))),
                  expected_cash_inflows=(FutureCashNeed('income', D(2000), day + timedelta(days=2)),))
    portfolio = replace(book(5000), lots=(replace(book().lots[0], cost_basis=D(25000)),))
    assert portfolio.gain_ratio == D('.5')
    assert compute_tax_position(portfolio, cfg).expected_future_gains == 0
    cfg = replace(cfg, expected_cash_inflows=())
    assert compute_tax_position(portfolio, cfg).expected_future_gains == 1000
