"""The drift penalty must be covariance-weighted, not identity-weighted.

Two portfolios, identical in dollars: a $200K overweight held at a +$40K
long-term gain (20% gain ratio, 4.8c/$ marginal tax) against a $200K
Bonds underweight. In one the overweight is Emerging (sigma 20%); in the
other it is US (sigma 15%). At the starting deviation the marginal CE
risk relief is ~7.2c/$ for Emerging-vs-Bonds but only ~4.1c/$ for
US-vs-Bonds. A covariance-weighted penalty trims the first (partially,
until the margin binds) and holds the second. An identity-weighted
penalty prices both the same and cannot split them.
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


def _config() -> Config:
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
    )


def _solve(overweight_cls: str, symbol: str):
    """`overweight_cls` +$200K against Bonds -$200K; third class on target."""
    on_target_cls = "US" if overweight_cls == "Emerging" else "Emerging"
    allocation = {
        overweight_cls: D("300000"),
        on_target_cls: D("500000"),
        "Bonds": D("200000"),
    }
    target_pct = {
        overweight_cls: D("0.10"),
        on_target_cls: D("0.50"),
        "Bonds": D("0.40"),
    }
    lot = OptLot(
        idx=0, symbol=symbol, quantity=D("2000"),
        market_value=D("200000"), pnl=D("40000"),
        is_long_term=True, asset_class=overweight_cls, is_etf=True,
        swap_target=None, wash_restricted=False,
    )
    data = ProblemData.build(
        etf_loss_lots=[],
        stk_loss_lots=[],
        symbol_infos={},
        allocation=allocation,
        target_pct=target_pct,
        config=_config(),
        cash_available=D("1000"),
        simplification_value=25.0,
        buy_symbols_list=[("BSV", "Bonds")],
        drift_band=0.05,
        etf_rebal_lots=[lot],
        cashflow_bond_floor=0.0,
    )
    return build_and_solve(
        data, TOTAL_VALUE,
        starting_overall=D("0"),
        expected_future_gains=D("0"),
    )


def test_volatile_overweight_is_sold():
    """Emerging vs Bonds: 7.2c/$ of marginal relief beats 4.8c/$ of tax."""
    result = _solve("Emerging", "VWO")
    sold = {a.symbol for a in result.etf_rebal_sells}
    assert "VWO" in sold, (
        "solver held a 20%-sigma overweight whose CE risk cost exceeds "
        "the tax — is the drift penalty still identity-weighted?"
    )


def test_calmer_overweight_is_held():
    """US vs Bonds, same dollars: 4.1c/$ of relief loses to 4.8c/$ of tax."""
    result = _solve("US", "SCHB")
    sold = {a.symbol for a in result.etf_rebal_sells}
    assert "SCHB" not in sold, (
        "solver paid 4.8c/$ of gain tax for 4.1c/$ of risk relief — the "
        "penalty is not distinguishing risk across classes"
    )
