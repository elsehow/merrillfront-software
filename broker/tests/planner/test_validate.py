"""Tests for TradePlan validator."""

from dataclasses import replace
from decimal import Decimal

import pytest

from src.planner.optimizer.trade_plan import BuyAction, SellAction, TradePlan
from src.planner.optimizer.validate import validate_plan


def _plan(
    sells: tuple[SellAction, ...] = (),
    buys: tuple[BuyAction, ...] = (),
    post_trade_allocation: dict[str, float] | None = None,
    cashflow_bond_floor: float = 0.0,
    total_gains_realized: float | None = None,
    total_losses_harvested: float | None = None,
) -> TradePlan:
    # The gain-accounting postcondition requires reported totals to be
    # backed by emitted sells, so default the totals to what the sells
    # actually realize; tests doctor them explicitly to trigger it.
    if total_gains_realized is None:
        total_gains_realized = sum(s.pnl for s in sells if s.pnl > 0)
    if total_losses_harvested is None:
        total_losses_harvested = sum(-s.pnl for s in sells if s.pnl < 0)
    return TradePlan(
        sells=sells, buys=buys,
        post_trade_allocation=post_trade_allocation or {"Bonds": 50_000.0},
        cashflow_bond_floor=cashflow_bond_floor,
        net_benefit=0.0, tax_alpha=0.0,
        total_losses_harvested=total_losses_harvested,
        total_gains_realized=total_gains_realized, transaction_cost=0.0,
        solver_status="optimal",
    )


def _sell(symbol: str, pnl: float) -> SellAction:
    return SellAction(
        symbol=symbol, asset_class="Stocks",
        market_value=10_000.0, pnl=pnl, lot_idx=0, action="sell",
    )


def _buy(symbol: str) -> BuyAction:
    return BuyAction(symbol=symbol, asset_class="Bonds", dollars=10_000.0)


# -- Wash-sale checks --

def test_no_wash_sale():
    """Sell BND at loss, buy BSV (different symbol) -> no violation."""
    plan = _plan(sells=(_sell("BND", pnl=-500.0),), buys=(_buy("BSV"),))
    assert validate_plan(plan) == []


def test_wash_sale_detected():
    """Sell BND at loss, buy BND -> wash sale violation."""
    plan = _plan(sells=(_sell("BND", pnl=-500.0),), buys=(_buy("BND"),))
    violations = validate_plan(plan)
    assert len(violations) == 1
    assert violations[0].kind == "wash_sale"


def test_loss_smaller_than_decimal_resolution_still_blocks_a_repurchase():
    plan = _plan(sells=(_sell("BND", pnl=-1e-30),), buys=(_buy("BND"),))
    assert [violation.kind for violation in validate_plan(plan)] == ["wash_sale"]


def test_gain_sell_then_buy_same_is_ok():
    """Sell VTI at a gain, buy VTI -> no violation."""
    plan = _plan(sells=(_sell("VTI", pnl=1200.0),), buys=(_buy("VTI"),))
    assert validate_plan(plan) == []


# -- Bond-floor checks --

def test_floor_satisfied():
    plan = _plan(post_trade_allocation={"Bonds": 50_000.0}, cashflow_bond_floor=40_000.0)
    assert validate_plan(plan) == []


def test_floor_violated():
    plan = _plan(post_trade_allocation={"Bonds": 30_000.0}, cashflow_bond_floor=40_000.0)
    violations = validate_plan(plan)
    assert len(violations) == 1
    assert violations[0].kind == "bond_floor"


def test_no_floor_no_violation():
    plan = _plan(post_trade_allocation={"Bonds": 0.0}, cashflow_bond_floor=0.0)
    assert validate_plan(plan) == []


# -- Gain-accounting checks (reported tax totals must be backed by orders) --

def test_gain_accounting_consistent_plan_passes():
    """Reported totals matching emitted sell PnL -> no violation."""
    plan = _plan(
        sells=(_sell("VTI", pnl=1200.0), _sell("BND", pnl=-500.0)),
        total_gains_realized=1200.0,
        total_losses_harvested=500.0,
    )
    assert validate_plan(plan) == []


def test_gain_accounting_fires_on_phantom_gains():
    """Reported gains with no emitted sell orders backing them -> violation.

    This is the phantom-consolidation bug shape: the solver charged a
    consolidated symbol's full unrealized gain (C6) while assemble_plan
    emitted no sell for its gain lots."""
    plan = _plan(
        sells=(_sell("EXAMPLE", pnl=125.0),),
        total_gains_realized=900.0,  # claims far more than the orders realize
    )
    violations = validate_plan(plan)
    assert len(violations) == 1
    assert violations[0].kind == "gain_accounting"
    assert "gains" in violations[0].message


def test_gain_accounting_fires_on_phantom_losses():
    """Reported harvested losses not backed by emitted sells -> violation."""
    plan = _plan(
        sells=(_sell("BND", pnl=-500.0),),
        total_losses_harvested=5_000.0,
    )
    violations = validate_plan(plan)
    assert len(violations) == 1
    assert violations[0].kind == "gain_accounting"
    assert "losses" in violations[0].message


def test_gain_accounting_tolerates_rounding():
    """Sub-dollar drift (float rounding, rebal share-rounding) is absorbed."""
    plan = _plan(
        sells=(_sell("VTI", pnl=1200.40),),
        total_gains_realized=1200.0,
    )
    assert validate_plan(plan) == []


def test_foreign_currency_cannot_fund_usd_buys_or_usd_reserve():
    from decimal import Decimal as D
    from src.planner.types import Cash, Portfolio
    from tests.planner.test_optimizer import _config
    config = _config(min_cash_reserve=D(2000))
    book = Portfolio((), Cash('USD', D(2200), balances=(('USD', D(2000)), ('CAD', D(300)))), (), (), None)
    buy = _plan(buys=(BuyAction('VGSH', 'Bonds', 100),))
    assert [v.kind for v in validate_plan(buy, portfolio=book, config=config)] == ['budget']
    assert validate_plan(_plan(), portfolio=book, config=config) == []
    funded = replace(book, cash=Cash('USD', D(2300), balances=(('USD', D(2100)), ('CAD', D(300)))))
    assert validate_plan(buy, portfolio=funded, config=config) == []


@pytest.mark.parametrize("changes", [
    {"transaction_cost": float("nan")},
    {"total_gains_realized": float("inf")},
    {"post_trade_allocation": {"Bonds": Decimal("NaN")}},
    {"buys": (BuyAction("BSV", "Bonds", float("nan")),)},
    {"sells": (_sell("BND", pnl=float("nan")),)},
])
def test_nonfinite_proposals_fail_closed(changes):
    violations = validate_plan(replace(_plan(), **changes))
    assert [violation.kind for violation in violations] == ["invalid_input"]


def test_native_validator_checks_prorated_source_basis_and_cumulative_quantity():
    from tests.planner.test_optimizer_stages import _lot, _portfolio

    book = _portfolio([_lot("VTI", 10, cost=750, price=100)])
    sell = replace(_sell("VTI", pnl=150), quantity=6, market_value=600)
    assert validate_plan(_plan(sells=(sell,)), portfolio=book) == []

    too_many = validate_plan(_plan(sells=(sell, sell)), portfolio=book)
    assert [violation.kind for violation in too_many] == ["lot_quantity"]

    wrong_basis = validate_plan(_plan(sells=(replace(sell, pnl=151),)), portfolio=book)
    assert [violation.kind for violation in wrong_basis] == ["lot_basis"]
