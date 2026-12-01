"""Two solver-side fixes from the 2026-09-01 audit.

C15/C16: whether a fund with a loss lot may be bought is decided with the
harvest, not before it — and opening a ticker costs what closing one earns.
Absorption: a loss absorbed by a plan gain forgoes its carryforward value,
not the basis-reset penalty (which the harvest pays regardless), so a matched
harvest-and-absorb pair is worth nothing, as it should be.
"""

import dataclasses
from datetime import timedelta
from decimal import Decimal as D

import cvxpy as cp
import numpy as np
import pytest

from src.planner import clock
from src.planner.optimizer.objective import _obj_absorption
from src.planner.optimizer.solver import _compute_rates, _create_variables
from src.planner.optimizer.types import SymbolInfo
from tests.planner import test_optimizer as T
from tests.planner.test_symbol_level_buys import (
    TODAY, THREE_MONTHS_AGO, _config, _lot, _portfolio, _run,
)


class TestJointBuyAndHarvest:
    def test_unsellable_loss_lot_does_not_push_buys_into_a_new_ticker(self):
        """VTI holds a loss lot bought inside the wash window (cannot be
        sold, C2). Cash must still go to VTI, not to ITOT — a second US
        ticker the plan would then pay $150/symbol to consolidate later."""
        lots = [
            _lot("VTI", 50, 5000, 180),
            _lot("VTI", 10, 2200, 180, open_date=TODAY - timedelta(days=5)),  # -$400, wash-restricted
            _lot("VEA", 100, 4000, 55),
            _lot("VWO", 30, 1000, 48),
            _lot("BND", 100, 7000, 75),
        ]
        with clock.freeze(TODAY):
            plan = _run(_portfolio(lots, cash=20000))
        assert plan.solver_status == "optimal"
        assert not [s for s in plan.sells if s.symbol == "VTI"]
        us_buys = {b.symbol for b in plan.buys if b.asset_class == "US"}
        assert us_buys == {"VTI"}
        assert plan.simplification_value == 0.0  # nothing opened, nothing closed

    def test_harvesting_the_loss_lot_routes_the_buy_to_the_swap_target(self):
        """The same book with the loss lot sellable: the harvest is worth
        more than the $150 ticker, so the plan sells VTI at a loss and the
        replacement buy must be ITOT (C15), priced as one opened ticker."""
        lots = [
            _lot("VTI", 50, 5000, 180),
            _lot("VTI", 20, 6000, 180, open_date=THREE_MONTHS_AGO),  # -$2,400
            _lot("VEA", 100, 4000, 55),
            _lot("VWO", 30, 1000, 48),
            _lot("BND", 100, 7000, 75),
        ]
        with clock.freeze(TODAY):
            plan = _run(_portfolio(lots, cash=20000))
        assert plan.solver_status == "optimal"
        assert [s for s in plan.sells if s.symbol == "VTI" and s.pnl < 0]
        us_buys = {b.symbol for b in plan.buys if b.asset_class == "US"}
        assert us_buys == {"ITOT"}
        assert plan.simplification_value == -float(_config().simplification_value_per_symbol)


def _pair_config():
    return dataclasses.replace(
        T._config(),
        commission_per_share=D("0"), min_commission=D("0"),
        estimated_spread_pct=D("0"), step_up_at_death=False,
    )


class TestAbsorptionChargesGrossCarryforward:
    def test_absorption_coefficient_is_the_pre_penalty_rate(self):
        cfg = _pair_config()
        r = _compute_rates(cfg, None, 0.0, {}, D("-25000"), D("80000"), D("1000000"))
        assert r.cv_st_gross > r.cv_st and r.cv_lt_gross > r.cv_lt
        d = T.ProblemData.build(
            etf_loss_lots=[], stk_loss_lots=[T._stk_lot("X", 5000, -1000)],
            symbol_infos={}, allocation={"US": D("600000"), "Bonds": D("400000")},
            target_pct={"US": D("0.6"), "Bonds": D("0.4")}, config=cfg,
            cash_available=D("0"), simplification_value=0.0, buy_symbols_list=[],
        )
        v = _create_variables(0, 1, 0, 2, 0)
        v.excess_absorbed.value = 0.0
        v.absorbed.value = 1.0
        assert sum(_obj_absorption(v, r, d)).value == pytest.approx(r.cv_st_gross - r.blended_gain_rate)

    def test_matched_harvest_and_absorb_pair_adds_no_value(self):
        """Harvest a $1,000 loss and consolidate a $1,000 gain: tax now is
        zero and the two basis resets cancel, so offering the gain symbol
        adds nothing over harvesting alone. Before the fixes it added
        gain_deferral_credit x $1,000 (penalty refunded through the
        absorption charge), or — once that charge was gross — the loss's
        full $3K-zone value, because the model treated Schedule D netting
        as optional and kept the loss "unused" beside the gain."""
        loss = T._stk_lot("LOSER", 5000, -1000, idx=0)
        gain_lot = T._stk_lot("GAINER", 5000, 1000, idx=1)
        symbols = {
            "GAINER": SymbolInfo(
                symbol="GAINER", total_mv=D("5000"), total_gain=D("1000"),
                total_loss=D("0"), st_gain=D("0"), lt_gain=D("1000"), lot_count=1,
                losing_lot_indices=(), all_lt_by=None, gaining_lots=(gain_lot,)),
        }
        kw = dict(simplification_value=0.0, starting_overall=0,
                  expected_future_gains=0, cash=0, config=_pair_config())
        alone = T._solve(stk_lots=[loss], **kw)
        pair = T._solve(stk_lots=[loss], symbols=symbols, **kw)
        assert alone.solver_status == pair.solver_status == "optimal"
        assert float(alone.net_benefit) > 100  # the harvest itself is real
        assert float(pair.net_benefit) - float(alone.net_benefit) <= 1.0
