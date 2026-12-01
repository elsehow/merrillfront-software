"""Regression: the budget constraint must count stock-harvest proceeds.

C10 originally funded buys from cash plus ETF sell/rebal proceeds only. Cash
raised by harvesting individual *stock* lots was invisible to it, so the
solver could sell stocks for the tax benefit and leave the proceeds idle.

Below, US sits at 50% against a 90% target, so every dollar the solver can
spend goes into it. The harvest is worth taking on its own tax merits, and
the $50K it raises should be spendable. Before the fix buys were capped at
the $1K of cash on hand no matter how much stock was sold.
"""

from decimal import Decimal as D

from src.planner.config import Config, TaxRates
from src.planner.optimizer import OptLot, ProblemData, build_and_solve


TOTAL_VALUE = D("1000000")
ALLOCATION = {"US": D("500000"), "Bonds": D("500000")}
TARGET_PCT = {"US": D("0.90"), "Bonds": D("0.10")}

CASH = D("1000")
STOCK_MV = D("50000")


def _config() -> Config:
    return Config(
        allocations={"target": TARGET_PCT},
        default_allocation="target",
        eligible_funds=["VTI"],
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
    )


STOCK_LOT = OptLot(
    idx=0, symbol="ACME", quantity=D("500"),
    market_value=STOCK_MV, pnl=D("-5000"),
    is_long_term=True, asset_class="US", is_etf=False,
    swap_target=None, wash_restricted=False,
)


def _solve():
    data = ProblemData.build(
        etf_loss_lots=[],
        stk_loss_lots=[STOCK_LOT],
        symbol_infos={},
        allocation=ALLOCATION,
        target_pct=TARGET_PCT,
        config=_config(),
        cash_available=CASH,
        simplification_value=25.0,
        buy_symbols_list=[("VTI", "US")],
        drift_band=0.05,
        etf_rebal_lots=[],
        cashflow_bond_floor=0.0,
    )
    return build_and_solve(
        data, TOTAL_VALUE,
        starting_overall=D("0"),
        expected_future_gains=D("0"),
    )


def test_stock_harvest_proceeds_fund_the_replacement_buy():
    """Harvesting a stock lot pays for buying the class back."""
    result = _solve()

    harvested = {a.symbol for a in result.stock_harvests}
    assert "ACME" in harvested, (
        "solver declined to harvest — its proceeds are missing from the budget, "
        "so the reinvestment C11 requires looks unaffordable"
    )

    bought = sum(result.buys.values())
    assert bought >= STOCK_MV, (
        f"expected the ${STOCK_MV:,} of proceeds to be reinvested, bought ${bought:,}"
    )


def test_buys_never_exceed_cash_plus_realised_proceeds():
    """The budget still binds — proceeds are credited, not invented."""
    result = _solve()

    proceeds = sum(
        STOCK_LOT.market_value
        for a in result.stock_harvests
        if a.symbol == STOCK_LOT.symbol
    )
    bought = sum(result.buys.values())
    assert bought <= CASH + proceeds + D("1"), (
        f"bought ${bought:,} against ${CASH + proceeds:,} of available funds"
    )
