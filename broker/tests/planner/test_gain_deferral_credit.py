"""No step-up at death => realizing a gain costs only the tax's time value.

Under a US step-up, deferring a gain to death escapes the tax entirely, so
selling forfeits the full rate. Under deemed disposition (Canada, ITA
70(5)) the tax is paid eventually regardless: selling now only surrenders
an interest-free loan. The optimizer models this as a credit of
rate_lt x discount_factor per realized gain dollar.

Scenario: $200K Emerging overweight at a +$80K long-term gain (40% gain
ratio) against a Bonds underweight. Full-freight marginal tax is 9.6c/$
against ~7.2c/$ of marginal CE risk relief — a step-up investor holds.
With deemed disposition the net cost falls to ~4c/$ — the same investor
sells. Dammon-Spatt-Zhang (2001) Section 3.1.
"""

from decimal import Decimal as D

from src.planner.config import (
    AssetCMA, CapitalMarketAssumptions, Config, TaxRates,
)
from src.planner.optimizer import OptLot, ProblemData, build_and_solve


TOTAL_VALUE = D("1000000")

CMA = CapitalMarketAssumptions(
    assets={
        "US": AssetCMA(mu=0.05, sigma=0.15),
        "Emerging": AssetCMA(mu=0.075, sigma=0.20),
        "Bonds": AssetCMA(mu=0.04, sigma=0.025),
    },
    correlations={"US_Emerging": 0.68, "US_Bonds": 0.05, "Emerging_Bonds": 0.08},
)

GAIN_LOT = OptLot(
    idx=0, symbol="VWO", quantity=D("2000"),
    market_value=D("200000"), pnl=D("80000"),
    is_long_term=True, asset_class="Emerging", is_etf=True,
    swap_target=None, wash_restricted=False,
)


def _config(step_up: bool) -> Config:
    return Config(
        allocations={"target": {}},
        default_allocation="target",
        eligible_funds=["BSV"],
        tolerance=D("0.01"),
        expense_ratios={},
        tax_rates=TaxRates(short_term=D("0.32"), long_term=D("0.24")),
        max_data_staleness_days=2,
        wash_sale_window_days=31,
        buy_limit_buffer=D("0.005"),
        commission_per_share=D("0.0035"),
        min_commission=D("0.35"),
        estimated_spread_pct=D("0.0001"),
        min_cash_reserve=D("0"),
        loss_carryforward_st=D("0"),
        loss_carryforward_lt=D("0"),
        future_cash_needs=(),
        expected_cash_inflows=(),
        cma=CMA,
        risk_aversion=3.0,
        drift_duration_years=3.0,
        step_up_at_death=step_up,
    )


def _solve(step_up: bool):
    allocation = {
        "Emerging": D("300000"),
        "US": D("500000"),
        "Bonds": D("200000"),
    }
    target_pct = {
        "Emerging": D("0.10"),
        "US": D("0.50"),
        "Bonds": D("0.40"),
    }
    data = ProblemData.build(
        etf_loss_lots=[],
        stk_loss_lots=[],
        symbol_infos={},
        allocation=allocation,
        target_pct=target_pct,
        config=_config(step_up),
        cash_available=D("1000"),
        simplification_value=25.0,
        buy_symbols_list=[("BSV", "Bonds")],
        drift_band=0.05,
        etf_rebal_lots=[GAIN_LOT],
        cashflow_bond_floor=0.0,
    )
    return build_and_solve(
        data, TOTAL_VALUE,
        starting_overall=D("0"),
        expected_future_gains=D("0"),
    )


def test_step_up_household_holds_the_gain():
    """9.6c/$ of forfeited step-up beats 7.2c/$ of marginal risk relief."""
    result = _solve(step_up=True)
    sold = {a.symbol for a in result.etf_rebal_sells}
    assert "VWO" not in sold, (
        "solver sold despite a step-up making the full tax a dead loss — "
        "is gain_deferral_credit being applied when it shouldn't be?"
    )


def test_deemed_disposition_household_sells_it():
    """The tax is owed anyway: ~4c/$ of time value loses to 7.2c/$."""
    result = _solve(step_up=False)
    sold = {a.symbol for a in result.etf_rebal_sells}
    assert "VWO" in sold, (
        "solver priced the gain at full freight despite deemed "
        "disposition — the extinguished future liability isn't credited"
    )
