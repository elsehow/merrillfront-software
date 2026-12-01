"""Regression: rebal gains must flow through C6 absorption netting.

IRS Schedule D nets all realized gains against losses and carryforward.
C6 originally counted only consolidation gains in `total_gains`, so a
rebal gain lot paid full freight even when the household carried a loss
carryforward big enough to absorb it — the optimizer would refuse
gain-realizing rebalance sales that were actually tax-free.

Below, Emerging sits 2x over target with a +$80K long-term gain lot (40%
gain ratio), and the account carries a $50K loss carryforward ($47K of
free room). Unnetted, the marginal tax of 9.6c/$ exceeds the marginal
drift relief of 8c/$ at the starting deviation, so the solver sells
nothing. Against free room the marginal tax is ~0 until the room is
exhausted — the solver sells into it. (rebal is continuous, so hold/sell
margins here are marginal rates, not lot-average ones.)
"""

from decimal import Decimal as D

from src.planner.config import Config, TaxRates
from src.planner.optimizer import OptLot, ProblemData, build_and_solve


TOTAL_VALUE = D("1000000")
ALLOCATION = {"US": D("700000"), "Emerging": D("300000")}
TARGET_PCT = {"US": D("0.90"), "Emerging": D("0.10")}

CASH = D("1000")

REBAL_GAIN_LOT = OptLot(
    idx=0, symbol="VWO", quantity=D("2000"),
    market_value=D("200000"), pnl=D("80000"),
    is_long_term=True, asset_class="Emerging", is_etf=True,
    swap_target=None, wash_restricted=False,
)


def _config() -> Config:
    return Config(
        allocations={"target": TARGET_PCT},
        default_allocation="target",
        eligible_funds=["VTI", "VWO"],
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


def _solve(starting_overall: D):
    data = ProblemData.build(
        etf_loss_lots=[],
        stk_loss_lots=[],
        symbol_infos={},
        allocation=ALLOCATION,
        target_pct=TARGET_PCT,
        config=_config(),
        cash_available=CASH,
        simplification_value=25.0,
        buy_symbols_list=[("VTI", "US")],
        drift_band=0.05,
        etf_rebal_lots=[REBAL_GAIN_LOT],
        cashflow_bond_floor=0.0,
    )
    return build_and_solve(
        data, TOTAL_VALUE,
        starting_overall=starting_overall,
        expected_future_gains=D("0"),
    )


def test_carryforward_free_room_unlocks_gain_realizing_rebalance():
    """With $47K of free room, gains are tax-free until it's spent — sell."""
    result = _solve(starting_overall=D("-50000"))

    sold = {a.symbol for a in result.etf_rebal_sells}
    assert "VWO" in sold, (
        "solver held a fully-absorbable gain — rebal gains are missing "
        "from C6, so carryforward free room can't reach them"
    )
    # Cash tax is sheltered, but the retained loss asset still has value.
    assert 0 < float(result.total_gains_realized) < 47000



def test_without_free_room_the_same_gain_is_held():
    """No carryforward: 9.6c/$ marginal tax > 8c/$ marginal relief — hold.

    Guards the test above against passing for the wrong reason (drift
    pressure alone forcing the sale regardless of netting).
    """
    result = _solve(starting_overall=D("0"))

    sold = {a.symbol for a in result.etf_rebal_sells}
    assert "VWO" not in sold, (
        "solver sold the gain lot with no loss offset available — the "
        "drift/tax trade-off changed, re-derive this test's margins"
    )
