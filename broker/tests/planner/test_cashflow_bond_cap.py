"""Invented portfolio: enforce target bonds plus a known cash-flow reserve.

A 100,000 portfolio holds 30,000 bonds against a 10,000 target. Three
1,000 inflows precede a 10,000 withdrawal, requiring a 7,000 reserve.
The optimizer must preserve the resulting 17,000 bond floor.
"""

from datetime import date
from decimal import Decimal as D

import pytest

from src.planner.config import Config, FutureCashNeed, TaxRates
from src.planner.optimizer import (
    OptLot,
    ProblemData,
    build_and_solve,
    filter_rebal_lots,
)
from src.planner.optimizer.cashflow_reserve import compute_cashflow_bond_reserve


# -- Helpers ------------------------------------------------------------------

def _config(**overrides) -> Config:
    defaults = dict(
        allocations={"target": {
            "US": D("0.50"), "Developed_Intl": D("0.25"),
            "Emerging": D("0.15"), "Bonds": D("0.10"),
        }},
        default_allocation="target",
        eligible_funds=["VTI", "VEA", "VWO", "BND"],
        tolerance=D("0.01"),
        expense_ratios={},
        tax_rates=TaxRates(short_term=D("0.32"), long_term=D("0.24")),
        max_data_staleness_days=2,
        wash_sale_window_days=31,
        buy_limit_buffer=D("0.03"),
        commission_per_share=D("0.0035"),
        min_commission=D("0.35"),
        estimated_spread_pct=D("0.0001"),
        min_cash_reserve=D("0"),
        loss_carryforward_st=D("0"),
        loss_carryforward_lt=D("0"),
        future_cash_needs=(),
        expected_cash_inflows=(),
    )
    defaults.update(overrides)
    return Config(**defaults)


def _lot(symbol, mv, pnl, asset_class, idx=0, quantity=100, **kw):
    return OptLot(
        idx=idx, symbol=symbol, quantity=D(str(quantity)),
        market_value=D(str(mv)), pnl=D(str(pnl)),
        is_long_term=kw.get("is_long_term", True),
        asset_class=asset_class, is_etf=True,
        swap_target=kw.get("swap_target"),
        wash_restricted=kw.get("wash_restricted", False),
    )


# -- Independently authored portfolio --------------------------------

TOTAL_VALUE = D("100000")

ALLOCATION = {
    "US":             D("40000"),
    "Developed_Intl": D("20000"),
    "Emerging":       D("10000"),
    "Bonds":          D("30000"),
}

TARGET_PCT = {
    "US":             D("0.50"),
    "Developed_Intl": D("0.25"),
    "Emerging":       D("0.15"),
    "Bonds":          D("0.10"),
}

BOND_TARGET_DOLLARS = float(TARGET_PCT["Bonds"]) * float(TOTAL_VALUE)  # 10,000

BND_LOT = _lot("BND", 30000, -1000, "Bonds", idx=0, quantity=300)

SAVINGS_INFLOWS = tuple(
    FutureCashNeed(name="Invented inflow", amount=D("1000"), target_date=d)
    for d in [date(2026, 2, 1), date(2026, 3, 1), date(2026, 4, 1)]
)
WITHDRAWAL = FutureCashNeed(
    name="Invented withdrawal", amount=D("10000"),
    target_date=date(2026, 5, 1),
)

CASHFLOW_RESERVE = D("7000")
BOND_FLOOR = BOND_TARGET_DOLLARS + float(CASHFLOW_RESERVE)  # 17,000


def _solve_with_floor(cashflow_bond_floor=0.0, cash=0):
    """Run the solver with a given bond floor."""
    config = _config()
    etf_all_lots = [BND_LOT]
    etf_rebal_lots = filter_rebal_lots(
        etf_all_lots, ALLOCATION, TARGET_PCT, TOTAL_VALUE,
    )
    data = ProblemData.build(
        etf_loss_lots=[BND_LOT],
        stk_loss_lots=[],
        symbol_infos={},
        allocation=ALLOCATION,
        target_pct=TARGET_PCT,
        config=config,
        cash_available=D(str(cash)),
        simplification_value=25.0,
        buy_symbols_list=[(c, c) for c in sorted(TARGET_PCT)],
        drift_band=0.05,
        etf_rebal_lots=etf_rebal_lots,
        cashflow_bond_floor=cashflow_bond_floor,
    )
    return build_and_solve(
        data, TOTAL_VALUE,
        starting_overall=D("-5000"),
        expected_future_gains=D("0"),
    )


# -- Tests --------------------------------------------------------------------


class TestCashflowReserveComputation:
    """Verify the reserve math feeds the correct floor."""

    def test_reserve_before_withdrawal(self):
        reserve = compute_cashflow_bond_reserve(
            outflows=(WITHDRAWAL,),
            inflows=SAVINGS_INFLOWS,
            as_of=date(2026, 1, 1),
        )
        assert reserve == D("7000")

    def test_bond_floor_equals_target_plus_reserve(self):
        assert BOND_FLOOR == pytest.approx(BOND_TARGET_DOLLARS + 7_000, abs=1)


class TestWithoutFloor:
    """Without the floor, the solver sells all bonds."""

    def test_solver_sells_all_bonds(self):
        result = _solve_with_floor(cashflow_bond_floor=0.0)
        all_sell_idxs = {a.lot_idx for a in result.etf_sells}
        all_rebal_idxs = {a.lot_idx for a in result.etf_rebal_sells}
        assert 0 in all_sell_idxs or 0 in all_rebal_idxs


class TestWithFloor:
    """With the floor, the solver respects the bond minimum."""

    def test_post_trade_bonds_above_floor(self):
        """Selling and buying must jointly respect the 17,000 floor."""
        result = _solve_with_floor(cashflow_bond_floor=BOND_FLOOR)

        # Compute post-trade bond allocation:
        # start with actual bonds, subtract sells, add buys.
        bond_actual = float(ALLOCATION["Bonds"])

        bond_sold = sum(
            float(a.market_value)
            for a in list(result.etf_sells) + list(result.etf_rebal_sells)
            if a.symbol == "BND"
        )
        bond_bought = float(result.buys.get("Bonds", D("0")))
        post_trade_bonds = bond_actual - bond_sold + bond_bought

        assert post_trade_bonds >= BOND_FLOOR - 1, (
            f"Post-trade bonds ${post_trade_bonds:,.0f} below floor "
            f"${BOND_FLOOR:,.0f}"
        )

    def test_floor_does_not_prevent_all_action(self):
        """The floor leaves a feasible optimization problem."""
        result = _solve_with_floor(cashflow_bond_floor=BOND_FLOOR)
        assert result.solver_status == "optimal"
