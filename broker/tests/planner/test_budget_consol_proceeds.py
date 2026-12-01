"""Regression: consolidation proceeds are real — budgeted AND emitted.

The phantom-consolidation bug: consol[s]=1 was priced as a full liquidation
(C6 charged the symbol's whole unrealized gain, costs charged sell-all+buy)
but assemble_plan never emitted sell orders for the symbol's gain lots, and
C10/C11 pretended the position never left the portfolio. An all-gain symbol
could be "consolidated" for the simplification credit while producing no
order at all.

Post-fix, consolidation is executable: assemble_plan emits a sell per gain
lot, C10 credits their market value as budget proceeds, and C11 moves their
MV out of the class. This test pins the money-conservation invariant on an
all-gain consolidation: the solver reinvests the proceeds (impossible
before the fix — the budget knew nothing of them, capping buys at cash on
hand), yet total buys never exceed cash plus the proceeds of orders the
plan actually emits.
"""

from decimal import Decimal as D

from src.planner.config import Config, TaxRates
from src.planner.optimizer import OptLot, ProblemData, SymbolInfo, build_and_solve
from src.planner.optimizer.stages import (
    AllocationState,
    Classification,
    assemble_plan,
)
from src.planner.optimizer.validate import validate_plan


TOTAL_VALUE = D("1000000")
ALLOCATION = {"US": D("500000"), "Bonds": D("500000")}
TARGET_PCT = {"US": D("0.90"), "Bonds": D("0.10")}

CASH = D("1000")
STOCK_MV = D("50000")

# All-gain position: one LT lot, tiny embedded gain (fully absorbed by
# free room), so consolidation is clearly worth the $200 simplification.
GAIN_LOT = OptLot(
    idx=0, symbol="ALLGAIN", quantity=D("500"),
    market_value=STOCK_MV, pnl=D("50"),
    is_long_term=True, asset_class="US", is_etf=False,
    swap_target=None, wash_restricted=False,
)

SYMBOL_INFOS = {
    "ALLGAIN": SymbolInfo(
        symbol="ALLGAIN", total_mv=STOCK_MV,
        total_gain=D("50"), total_loss=D("0"),
        st_gain=D("0"), lt_gain=D("50"),
        lot_count=1, losing_lot_indices=(),
        all_lt_by=None,
        gaining_lots=(GAIN_LOT,),
    ),
}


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


def _solve():
    data = ProblemData.build(
        etf_loss_lots=[],
        stk_loss_lots=[],
        symbol_infos=SYMBOL_INFOS,
        allocation=ALLOCATION,
        target_pct=TARGET_PCT,
        config=_config(),
        cash_available=CASH,
        simplification_value=200.0,
        buy_symbols_list=[("VTI", "US")],
        drift_band=0.05,
        etf_rebal_lots=[],
        cashflow_bond_floor=0.0,
    )
    # Free room ≈ $22K (starting at -$25K) absorbs the $50 gain entirely.
    return build_and_solve(
        data, TOTAL_VALUE,
        starting_overall=D("-25000"),
        expected_future_gains=D("0"),
    )


def _assemble(result):
    classification = Classification(
        etf_loss_lots=(),
        stk_loss_lots=(),
        symbol_infos=SYMBOL_INFOS,
        etf_all_lots=(),
    )
    allocation = AllocationState(
        current=ALLOCATION, cashflow_bond_floor=0.0, rebal_lots=(),
    )
    return assemble_plan(result, classification, allocation)


def test_all_gain_consolidation_proceeds_fund_the_replacement_buy():
    """The consolidated symbol's proceeds are spendable — US is underweight
    and its MV leaves the class (C11), so the solver must buy it back, and
    C10 lets the consol proceeds pay for it. Before the fix the budget knew
    nothing of consol proceeds, capping buys at the $1K of cash."""
    result = _solve()

    assert result.solver_status == "optimal"
    assert "ALLGAIN" in result.consolidations, (
        "solver declined an obviously beneficial all-gain consolidation — "
        "its proceeds are missing from the budget, so the reinvestment C11 "
        "requires looks unaffordable"
    )

    bought = sum(result.buys.values())
    assert bought >= STOCK_MV - D("1"), (
        f"expected the ${STOCK_MV:,} of consolidation proceeds to be "
        f"reinvested, bought ${bought:,}"
    )


def test_buys_never_exceed_cash_plus_emitted_sell_proceeds():
    """Money conservation against EMITTED orders, not solver bookkeeping:
    every dollar of buys is funded by cash or a sell order the plan
    actually carries (the invariant the phantom consolidations violated)."""
    result = _solve()
    plan = _assemble(result)

    emitted_proceeds = sum(D(str(s.market_value)) for s in plan.sells)
    bought = sum(D(str(b.dollars)) for b in plan.buys)
    assert bought <= CASH + emitted_proceeds + D("1"), (
        f"bought ${bought:,} against ${CASH + emitted_proceeds:,} of "
        f"cash + emitted sell proceeds"
    )
    # And the proceeds are real orders: the all-gain symbol's full position
    # appears in plan.sells (this is what was missing before the fix).
    allgain = [s for s in plan.sells if s.symbol == "ALLGAIN"]
    assert len(allgain) == 1
    assert allgain[0].action == "consolidate"
    assert allgain[0].quantity == 500.0
    assert allgain[0].market_value == float(STOCK_MV)


def test_assembled_plan_passes_gain_accounting_postcondition():
    """The reported gain total is backed by the emitted consolidation sell,
    so the new validate.py gain-accounting postcondition is clean."""
    result = _solve()
    plan = _assemble(result)

    assert plan.total_gains_realized > 0  # the consol gain is really charged
    assert validate_plan(plan) == []
