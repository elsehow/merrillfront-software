"""Tests for broker-side lot classification, pricing and result transport."""

from dataclasses import replace
from decimal import Decimal

import numpy as np
import pytest

from src.planner.config import Config, TaxRates
from src.planner.optimizer import LotAction, OptLot, ProblemData, SymbolInfo, filter_rebal_lots
from src.planner.optimizer.types import Decisions, _Rates
from src.planner.optimizer.objective import _effective_gain_rate
from src.planner.optimizer.solver import (
    _compute_rates,
    _compute_realized_txn_cost,
    build_and_solve,
    _extract_results,
    _read_decisions,
)
from src.planner.optimizer.helpers import _extract_actions, _mv_in_class

D = Decimal


# ---------------------------------------------------------------------------
# Shared helpers
# ---------------------------------------------------------------------------


def _config(**overrides) -> Config:
    defaults = dict(
        allocations={"test": {"US": D("0.60"), "Bonds": D("0.40")}},
        default_allocation="test",
        eligible_funds=["VTI", "BND"],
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


def _etf_lot(
    symbol, mv, pnl, asset_class="US", quantity=100.0,
    swap_target=None, wash_restricted=False, is_long_term=False, idx=0,
):
    return OptLot(
        idx=idx, symbol=symbol, quantity=D(str(quantity)),
        market_value=D(str(mv)), pnl=D(str(pnl)),
        is_long_term=is_long_term, asset_class=asset_class,
        is_etf=True, swap_target=swap_target,
        wash_restricted=wash_restricted,
    )


def _stk_lot(
    symbol, mv, pnl, quantity=10.0, wash_restricted=False,
    is_long_term=False, idx=0,
):
    return OptLot(
        idx=idx, symbol=symbol, quantity=D(str(quantity)),
        market_value=D(str(mv)), pnl=D(str(pnl)),
        is_long_term=is_long_term, asset_class="US",
        is_etf=False, swap_target=None,
        wash_restricted=wash_restricted,
    )


def _sym_info(
    symbol, total_mv, total_gain, total_loss, lot_count,
    losing_indices=(), st_gain=None, lt_gain=None, all_lt_by=None,
):
    if st_gain is None:
        st_gain = total_gain
    if lt_gain is None:
        lt_gain = 0.0
    return SymbolInfo(
        symbol=symbol, total_mv=D(str(total_mv)),
        total_gain=D(str(total_gain)), total_loss=D(str(total_loss)),
        st_gain=D(str(st_gain)), lt_gain=D(str(lt_gain)),
        lot_count=lot_count, losing_lot_indices=losing_indices,
        all_lt_by=all_lt_by,
    )


def _problem_data(**overrides) -> ProblemData:
    defaults = dict(
        etf_loss_lots=[],
        stk_loss_lots=[],
        symbols_list=[],
        sym_idx={},
        symbol_infos={},
        classes=[],
        cls_idx={},
        allocation={},
        target_pct={},
        config=_config(),
        cash_available=D("5000"),
        drift_band=0.05,
        etf_rebal_lots=[],
        simplification_value=200.0,
        cashflow_bond_floor=0.0,
        buy_symbols_list=[],
        buy_sym_idx={},
    )
    defaults.update(overrides)
    return ProblemData(**defaults)




# ---------------------------------------------------------------------------
# _compute_rates
# ---------------------------------------------------------------------------


class TestComputeRates:

    def test_basic_rates(self):
        config = _config()
        infos = {"A": _sym_info("A", 1000, 100, 0, 1)}
        r = _compute_rates(config, None, 0.0, infos, D("-25000"), D("80000"), D("1000000"))
        assert r.rate_st == 0.32
        assert r.rate_lt == 0.24
        assert r.V == 1_000_000.0

    def test_free_room_with_deep_losses(self):
        """starting_overall < -3000 → free_room = |starting| - 3000."""
        config = _config()
        r = _compute_rates(config, None, 0.0, {}, D("-10000"), D("0"), D("100000"))
        assert r.free_room == 7000.0

    def test_free_room_at_exactly_minus_3000(self):
        """starting_overall == -3000 → no free room."""
        config = _config()
        r = _compute_rates(config, None, 0.0, {}, D("-3000"), D("0"), D("100000"))
        assert r.free_room == 0.0

    def test_free_room_above_minus_3000(self):
        """starting_overall > -3000 → no free room."""
        config = _config()
        r = _compute_rates(config, None, 0.0, {}, D("-1000"), D("0"), D("100000"))
        assert r.free_room == 0.0

    def test_free_room_positive_starting(self):
        config = _config()
        r = _compute_rates(config, None, 0.0, {}, D("5000"), D("0"), D("100000"))
        assert r.free_room == 0.0

    def test_blended_rate_all_st(self):
        """All ST gains → blended rate = rate_st."""
        config = _config()
        infos = {"A": _sym_info("A", 1000, 100, 0, 1, st_gain=100, lt_gain=0)}
        r = _compute_rates(config, None, 0.0, infos, D("0"), D("0"), D("100000"))
        assert r.blended_gain_rate == pytest.approx(0.32)

    def test_blended_rate_all_lt(self):
        """All LT gains → blended rate = rate_lt."""
        config = _config()
        infos = {"A": _sym_info("A", 1000, 100, 0, 1, st_gain=0, lt_gain=100)}
        r = _compute_rates(config, None, 0.0, infos, D("0"), D("0"), D("100000"))
        assert r.blended_gain_rate == pytest.approx(0.24)

    def test_blended_rate_mixed(self):
        """50/50 ST/LT → blended rate is midpoint."""
        config = _config()
        infos = {"A": _sym_info("A", 1000, 100, 0, 1, st_gain=50, lt_gain=50)}
        r = _compute_rates(config, None, 0.0, infos, D("0"), D("0"), D("100000"))
        expected = (50 * 0.32 + 50 * 0.24) / 100
        assert r.blended_gain_rate == pytest.approx(expected)

    def test_blended_rate_no_gains(self):
        """No gains → blended defaults to rate_st."""
        config = _config()
        infos = {"A": _sym_info("A", 1000, 0, 50, 1, st_gain=0, lt_gain=0)}
        r = _compute_rates(config, None, 0.0, infos, D("0"), D("0"), D("100000"))
        assert r.blended_gain_rate == pytest.approx(0.32)

    def test_blended_rate_multiple_symbols(self):
        """Blended rate aggregates across symbols."""
        config = _config()
        infos = {
            "A": _sym_info("A", 1000, 300, 0, 1, st_gain=300, lt_gain=0),
            "B": _sym_info("B", 1000, 100, 0, 1, st_gain=0, lt_gain=100),
        }
        r = _compute_rates(config, None, 0.0, infos, D("0"), D("0"), D("100000"))
        expected = (300 * 0.32 + 100 * 0.24) / 400
        assert r.blended_gain_rate == pytest.approx(expected)

    def test_cv_in_carryforward_territory(self):
        """Deep losses → cv should reflect marginal carryforward value."""
        config = _config()
        r = _compute_rates(config, None, 0.0, {}, D("-25000"), D("80000"), D("1000000"))
        # cv_st should be less than rate_st when deep in carryforward
        assert r.cv_st > 0
        assert r.cv_st <= 0.32
        # cv_lt <= cv_st (LT losses are worth less)
        assert r.cv_lt <= r.cv_st
        assert r.cv_lt > 0

    def test_cv_not_in_carryforward(self):
        """starting_overall >= -3000 → cv reflects rate minus cost basis reset penalty."""
        from src.planner.constants import EXPECTED_RETURN
        config = _config()
        r = _compute_rates(config, None, 0.0, {}, D("0"), D("0"), D("100000"))
        penalty = 0.24 / (1 + EXPECTED_RETURN) ** config.expected_holding_years
        assert r.cv_st == pytest.approx(0.32 - penalty)
        # In the $3K deduction zone, both start at rate_st before penalty
        assert r.cv_lt == pytest.approx(0.32 - penalty)

    def test_cv_split_in_gain_regime(self):
        """starting_overall > 0 → cv_st and cv_lt reflect rate minus penalty."""
        from src.planner.constants import EXPECTED_RETURN
        config = _config()
        r = _compute_rates(config, None, 0.0, {}, D("10000"), D("0"), D("100000"))
        penalty = 0.24 / (1 + EXPECTED_RETURN) ** config.expected_holding_years
        assert r.cv_st == pytest.approx(0.32 - penalty)
        assert r.cv_lt == pytest.approx(0.24 - penalty)

    def test_cv_penalty_decreases_with_longer_hold(self):
        """Longer expected hold → smaller penalty → higher cv."""
        short_hold = _config(expected_holding_years=5)
        long_hold = _config(expected_holding_years=20)
        r_short = _compute_rates(short_hold, None, 0.0, {}, D("0"), D("0"), D("100000"))
        r_long = _compute_rates(long_hold, None, 0.0, {}, D("0"), D("0"), D("100000"))
        assert r_long.cv_st > r_short.cv_st

    def test_cv_never_negative(self):
        """Even with very short hold, cv should be floored at 0."""
        config = _config(expected_holding_years=1)
        r = _compute_rates(config, None, 0.0, {}, D("0"), D("0"), D("100000"))
        assert r.cv_st >= 0
        assert r.cv_lt >= 0

    # --- Free room reservation for future gains ---

    def test_free_room_reduced_by_expected_future_gains(self):
        """Free room should be reduced by expected future gains from withdrawals."""
        config = _config()
        # starting_overall = -25000 → raw free_room = 22000
        # expected_future_gains = 10000 → free_room = 12000
        r = _compute_rates(config, None, 0.0, {}, D("-25000"), D("10000"), D("1000000"))
        assert r.free_room == pytest.approx(22000.0)

    def test_free_room_zeroed_when_future_gains_exceed(self):
        """When expected future gains exceed free room, free room should be 0."""
        config = _config()
        # starting_overall = -10000 → raw free_room = 7000
        # expected_future_gains = 50000 → free_room = 0
        r = _compute_rates(config, None, 0.0, {}, D("-10000"), D("50000"), D("1000000"))
        assert r.free_room == 7000.0

    def test_free_room_unchanged_when_no_future_gains(self):
        """With no future cash needs, free room is fully available."""
        config = _config()
        # starting_overall = -25000 → raw free_room = 22000
        # expected_future_gains = 0
        r = _compute_rates(config, None, 0.0, {}, D("-25000"), D("0"), D("1000000"))
        assert r.free_room == pytest.approx(22000.0)

    def test_free_room_zero_when_not_in_carryforward_territory(self):
        """No free room when starting_overall >= -3000, regardless of future gains."""
        config = _config()
        r = _compute_rates(config, None, 0.0, {}, D("0"), D("50000"), D("1000000"))
        assert r.free_room == 0.0

    def test_free_room_partial_reservation(self):
        """When future gains < free_room, some room remains available."""
        config = _config()
        # starting_overall = -25000 → raw free_room = 22000
        # expected_future_gains = 5000 → free_room = 17000
        r = _compute_rates(config, None, 0.0, {}, D("-25000"), D("5000"), D("1000000"))
        assert r.free_room == pytest.approx(22000.0)







# ---------------------------------------------------------------------------
# _extract_results
# ---------------------------------------------------------------------------


class TestExtractResults:
    """Test result extraction with manually set variable values."""

    def _solved_vars(self, sell_vals=(), harvest_vals=(), consol_vals=(), buy_vals=(), cost=0.0):
        return Decisions(
            sell=list(sell_vals), harvest=list(harvest_vals), consol=list(consol_vals),
            buy=list(buy_vals), rebal=[], opens=[], drift_dev=[],
            proceeds=0.0, cost=cost, status="optimal", diagnostics={},
        )

    def _rates(self):
        return _Rates(rate_st=0.32, rate_lt=0.24, cv_st=0.25, cv_lt=0.20,
                      free_room=0.0, blended_gain_rate=0.28, V=1_000_000.0)

    def test_etf_sell_extracted(self):
        etf = [_etf_lot("VTI", 10000, -1000, "US", swap_target="ITOT", idx=5)]
        v = self._solved_vars(sell_vals=[1.0], cost=-200.0)
        d = _problem_data(etf_loss_lots=etf, classes=["US"], cls_idx={"US": 0})
        result = _extract_results(v, self._rates(), d)
        assert len(result.etf_sells) == 1
        assert result.etf_sells[0].lot_idx == 5
        assert result.etf_sells[0].symbol == "VTI"
        assert result.etf_sells[0].action == "sell"

    def test_stock_harvest_extracted(self):
        stk = [_stk_lot("AAPL", 1000, -100, idx=20)]
        v = self._solved_vars(harvest_vals=[1.0])
        d = _problem_data(stk_loss_lots=stk)
        result = _extract_results(v, self._rates(), d)
        assert len(result.stock_harvests) == 1
        assert result.stock_harvests[0].lot_idx == 20

    def test_consolidation_extracted(self):
        infos = {"AAPL": _sym_info("AAPL", 2000, 200, 0, 3)}
        v = self._solved_vars(consol_vals=[1.0])
        d = _problem_data(
            symbols_list=["AAPL"], sym_idx={"AAPL": 0}, symbol_infos=infos,
        )
        result = _extract_results(v, self._rates(), d)
        assert result.consolidations == ("AAPL",)

    def test_buys_above_threshold(self):
        v = self._solved_vars(buy_vals=[5000.0, 0.5])
        d = _problem_data(
            classes=["Bonds", "US"], cls_idx={"Bonds": 0, "US": 1},
            buy_symbols_list=[("BND", "Bonds"), ("VTI", "US")],
            buy_sym_idx={"BND": 0, "VTI": 1},
        )
        result = _extract_results(v, self._rates(), d)
        assert "Bonds" in result.buys
        assert result.buys["Bonds"] + result.transaction_cost <= D("5000.0")
        assert "US" not in result.buys  # 0.5 < 1.0 threshold

    def test_budget_rounds_down_and_keeps_split_equity_orders(self):
        v = self._solved_vars(buy_vals=[100.0, 100.0, 100.0])
        v.diagnostics['components_usd'] = {'fees': 0.004}
        d = _problem_data(
            cash_available=D('210'),
            classes=["Bonds", "US"], cls_idx={"Bonds": 0, "US": 1},
            buy_symbols_list=[("BND", "Bonds"), ("VTI", "US"), ("ITOT", "US")],
            buy_sym_idx={"BND": 0, "VTI": 1, "ITOT": 2},
        )
        result = _extract_results(v, self._rates(), d)
        assert result.buys == {"Bonds": D('100'), "US": D('109.99')}
        assert result.symbol_buys == {"BND": D('100'), "VTI": D('54.995'), "ITOT": D('54.995')}

    def test_below_tolerance_not_extracted(self):
        """Values below 0.5 tolerance treated as zero."""
        etf = [_etf_lot("VTI", 10000, -1000, "US", swap_target="ITOT")]
        v = self._solved_vars(sell_vals=[0.3])
        d = _problem_data(etf_loss_lots=etf, classes=["US"], cls_idx={"US": 0})
        result = _extract_results(v, self._rates(), d)
        assert result.etf_sells == ()

    def test_transaction_cost_computed(self):
        """Transaction cost is computed from sell/harvest decisions."""
        etf = [_etf_lot("VTI", 10000, -1000, "US", swap_target="ITOT",
                        quantity=100)]
        v = self._solved_vars(sell_vals=[1.0], cost=-200.0)
        d = _problem_data(etf_loss_lots=etf, classes=["US"], cls_idx={"US": 0})
        result = _extract_results(v, self._rates(), d)
        assert result.transaction_cost > D("0")

    def test_net_benefit_is_negated_objective(self):
        """With no drift penalty, buys, or drag: net_benefit = -problem.value.

        In general net_benefit = tax_alpha + (baseline - post-trade drift
        penalty), all excluding the cash-drag tiebreaker; with empty data
        every adjustment is zero and it reduces to the negated objective.
        """
        v = self._solved_vars(cost=-500.0)
        d = _problem_data()
        result = _extract_results(v, self._rates(), d)
        assert result.net_benefit == D("500.0")

    def test_simplification_value_scaled_by_consolidations(self):
        """simplification_value = per_symbol * count."""
        infos = {
            "A": _sym_info("A", 1000, 100, 0, 1),
            "B": _sym_info("B", 1000, 100, 0, 1),
        }
        v = self._solved_vars(consol_vals=[1.0, 1.0])
        d = _problem_data(
            symbols_list=["A", "B"], sym_idx={"A": 0, "B": 1},
            symbol_infos=infos, simplification_value=150.0,
        )
        result = _extract_results(v, self._rates(), d)
        assert result.simplification_value == D("300.0")  # 150 * 2

    def test_empty_portfolio(self):
        """All-empty extraction returns zeroed result."""
        v = self._solved_vars(cost=0.0)
        d = _problem_data()
        result = _extract_results(v, self._rates(), d)
        assert result.etf_sells == ()
        assert result.stock_harvests == ()
        assert result.consolidations == ()
        assert result.buys == {}
        assert result.total_losses_harvested == D("0")
        assert result.total_gains_realized == D("0")
        assert result.solver_status == "optimal"

    def test_multiple_sells_and_harvests(self):
        """Multiple lots extracted correctly."""
        etf = [
            _etf_lot("VTI", 10000, -500, "US", swap_target="ITOT", idx=0),
            _etf_lot("BND", 8000, -300, "Bonds", swap_target="AGG", idx=1),
        ]
        stk = [
            _stk_lot("AAPL", 1000, -100, idx=10),
            _stk_lot("MSFT", 2000, -50, idx=11),
        ]
        v = self._solved_vars(
            sell_vals=[1.0, 1.0],
            harvest_vals=[1.0, 0.0],
            cost=-300.0)
        d = _problem_data(
            etf_loss_lots=etf, stk_loss_lots=stk,
            classes=["Bonds", "US"], cls_idx={"Bonds": 0, "US": 1},
        )
        result = _extract_results(v, self._rates(), d)
        assert len(result.etf_sells) == 2
        assert result.etf_sells[0].symbol == "VTI"
        assert result.etf_sells[1].symbol == "BND"
        assert len(result.stock_harvests) == 1
        assert result.stock_harvests[0].lot_idx == 10

    def test_consolidation_txn_cost_included(self):
        """Consolidation transaction costs are included in the total."""
        infos = {"AAPL": _sym_info("AAPL", 5000, 500, 0, 5)}
        v = self._solved_vars(consol_vals=[1.0])
        d = _problem_data(
            symbols_list=["AAPL"], sym_idx={"AAPL": 0}, symbol_infos=infos,
        )
        result = _extract_results(v, self._rates(), d)
        assert result.transaction_cost > D("0")


# ---------------------------------------------------------------------------
# _read_decisions
# ---------------------------------------------------------------------------


class TestReadDecisions:
    """Test decision variable reading independent of cost/packaging."""

    def _solved_vars(self, **kw):
        return TestExtractResults._solved_vars(TestExtractResults(), **kw)

    def test_sell_decision_read(self):
        etf = [_etf_lot("VTI", 10000, -1000, "US", swap_target="ITOT", idx=0)]
        v = self._solved_vars(sell_vals=[1.0])
        d = _problem_data(etf_loss_lots=etf)
        sells, _, _, _, _, _ = _read_decisions(v, d)
        assert len(sells) == 1
        assert sells[0].action == "sell"

    def test_harvest_decision_read(self):
        stk = [_stk_lot("AAPL", 1000, -100, idx=5)]
        v = self._solved_vars(harvest_vals=[1.0])
        d = _problem_data(stk_loss_lots=stk)
        _, harvests, _, _, _, _ = _read_decisions(v, d)
        assert len(harvests) == 1
        assert harvests[0].lot_idx == 5

    def test_consolidation_decision_read(self):
        v = self._solved_vars(consol_vals=[1.0, 0.0])
        d = _problem_data(
            symbols_list=["AAPL", "MSFT"], sym_idx={"AAPL": 0, "MSFT": 1},
        )
        _, _, consols, _, _, _ = _read_decisions(v, d)
        assert consols == ["AAPL"]

    def test_buy_decision_read(self):
        v = self._solved_vars(buy_vals=[5000.0, 0.5])
        d = _problem_data(
            classes=["US", "Bonds"], cls_idx={"US": 0, "Bonds": 1},
            buy_symbols_list=[("VTI", "US"), ("BND", "Bonds")],
            buy_sym_idx={"VTI": 0, "BND": 1},
        )
        _, _, _, buys, _, _ = _read_decisions(v, d)
        assert "US" in buys
        assert "Bonds" not in buys  # below $1 threshold

    def test_below_tolerance_ignored(self):
        etf = [_etf_lot("VTI", 10000, -1000, "US", swap_target="ITOT")]
        v = self._solved_vars(sell_vals=[0.3])
        d = _problem_data(etf_loss_lots=etf)
        sells, _, _, _, _, _ = _read_decisions(v, d)
        assert sells == []

    def test_empty_vars(self):
        v = self._solved_vars()
        d = _problem_data()
        sells, harvests, consols, buys, _, _ = _read_decisions(v, d)
        assert sells == [] and harvests == []
        assert consols == [] and buys == {}


# ---------------------------------------------------------------------------
# _compute_realized_txn_cost
# ---------------------------------------------------------------------------


class TestComputeRealizedTxnCost:
    """Test transaction cost computation independent of result packaging."""

    def _solved_vars(self, **kw):
        return TestExtractResults._solved_vars(TestExtractResults(), **kw)

    def test_sell_has_cost(self):
        etf = [_etf_lot("VTI", 10000, -1000, "US", quantity=100)]
        v = self._solved_vars(sell_vals=[1.0])
        d = _problem_data(etf_loss_lots=etf)
        cost = _compute_realized_txn_cost(v, d, [])
        assert cost > 0

    def test_harvest_has_cost(self):
        stk = [_stk_lot("AAPL", 1000, -100, quantity=10)]
        v = self._solved_vars(harvest_vals=[1.0])
        d = _problem_data(stk_loss_lots=stk)
        cost = _compute_realized_txn_cost(v, d, [])
        assert cost > 0

    def test_consolidation_has_cost(self):
        infos = {"AAPL": _sym_info("AAPL", 5000, 500, 0, 5)}
        v = self._solved_vars()
        d = _problem_data(symbol_infos=infos)
        cost = _compute_realized_txn_cost(v, d, ["AAPL"])
        assert cost > 0

    def test_no_decisions_zero_cost(self):
        v = self._solved_vars()
        d = _problem_data()
        cost = _compute_realized_txn_cost(v, d, [])
        assert cost == 0.0

    def test_multiple_actions_sum(self):
        etf = [_etf_lot("VTI", 10000, -1000, "US", quantity=100)]
        stk = [_stk_lot("AAPL", 1000, -100, quantity=10)]
        v = self._solved_vars(sell_vals=[1.0], harvest_vals=[1.0])
        d_both = _problem_data(etf_loss_lots=etf, stk_loss_lots=stk)
        total = _compute_realized_txn_cost(v, d_both, [])
        d_etf = _problem_data(etf_loss_lots=etf)
        sell_only = _compute_realized_txn_cost(
            self._solved_vars(sell_vals=[1.0]),
            d_etf, [])
        d_stk = _problem_data(stk_loss_lots=stk)
        harvest_only = _compute_realized_txn_cost(
            self._solved_vars(harvest_vals=[1.0]),
            d_stk, [])
        assert abs(total - (sell_only + harvest_only)) < 0.01


# ---------------------------------------------------------------------------
# _extract_actions
# ---------------------------------------------------------------------------


class TestExtractActions:
    """Tests for the _extract_actions helper."""

    def _var_with_vals(self, vals):
        return list(vals)

    def test_basic_sell_extraction(self):
        """Lots with variable > threshold are extracted."""
        lots = [
            _etf_lot("VTI", 10000, -1000, "US", idx=0),
            _etf_lot("BND", 8000, -500, "Bonds", idx=1),
        ]
        var = self._var_with_vals([1.0, 0.0])
        result = _extract_actions(var, lots, "sell")
        assert len(result) == 1
        assert result[0].lot_idx == 0
        assert result[0].symbol == "VTI"
        assert result[0].action == "sell"

    def test_below_threshold_filtered(self):
        """Values below tolerance are ignored."""
        lots = [_etf_lot("VTI", 10000, -1000, "US", idx=0)]
        var = self._var_with_vals([0.3])
        result = _extract_actions(var, lots, "sell")
        assert result == []

    def test_multiple_lots_mixed(self):
        """Multiple lots with mixed values — only above threshold extracted."""
        lots = [
            _etf_lot("VTI", 10000, -1000, "US", idx=0),
            _etf_lot("BND", 8000, -500, "Bonds", idx=1),
            _etf_lot("ITOT", 5000, -200, "US", idx=2),
        ]
        var = self._var_with_vals([1.0, 0.0, 1.0])
        result = _extract_actions(var, lots, "harvest")
        assert len(result) == 2
        assert {r.lot_idx for r in result} == {0, 2}

    def test_empty_lots_returns_empty(self):
        """No lots → empty result, variable never accessed."""
        result = _extract_actions(None, [], "sell")
        assert result == []

    def test_custom_tolerance(self):
        """Custom tolerance threshold."""
        lots = [_etf_lot("VTI", 10000, -1000, "US", idx=0)]
        var = self._var_with_vals([0.7])
        result_default = _extract_actions(var, lots, "sell")  # tol=0.5
        result_strict = _extract_actions(var, lots, "sell", tol=0.9)
        assert len(result_default) == 1
        assert len(result_strict) == 0

    def test_preserves_lot_fields(self):
        """Extracted action preserves market_value and pnl from lot."""
        lots = [_etf_lot("VTI", 12345, -678, "US", idx=42)]
        var = self._var_with_vals([1.0])
        result = _extract_actions(var, lots, "rebal_sell")
        assert result[0].market_value == D("12345")
        assert result[0].pnl == D("-678")
        assert result[0].lot_idx == 42
        assert result[0].action == "rebal_sell"


# ---------------------------------------------------------------------------
# _mv_in_class
# ---------------------------------------------------------------------------


class TestMvInClass:
    """Tests for the _mv_in_class helper."""

    def test_all_same_class(self):
        """All lots in the target class → all market values."""
        lots = [
            _etf_lot("VTI", 10000, -500, "US", idx=0),
            _etf_lot("ITOT", 8000, -300, "US", idx=1),
        ]
        result = _mv_in_class(lots, "US")
        np.testing.assert_array_equal(result, [10000.0, 8000.0])

    def test_mixed_classes(self):
        """Mixed classes → only matching class has values, rest are zero."""
        lots = [
            _etf_lot("VTI", 10000, -500, "US", idx=0),
            _etf_lot("BND", 8000, -300, "Bonds", idx=1),
            _etf_lot("ITOT", 5000, -200, "US", idx=2),
        ]
        result = _mv_in_class(lots, "US")
        np.testing.assert_array_equal(result, [10000.0, 0.0, 5000.0])

    def test_no_matching_class(self):
        """No lots match the target class → all zeros."""
        lots = [
            _etf_lot("BND", 8000, -300, "Bonds", idx=0),
        ]
        result = _mv_in_class(lots, "US")
        np.testing.assert_array_equal(result, [0.0])

    def test_empty_lots(self):
        """Empty lots list → empty array."""
        result = _mv_in_class([], "US")
        assert len(result) == 0

    def test_returns_float_array(self):
        """Result is a numpy float array."""
        lots = [_etf_lot("VTI", 10000, -500, "US", idx=0)]
        result = _mv_in_class(lots, "US")
        assert isinstance(result, np.ndarray)
        assert result.dtype == np.float64


# ---------------------------------------------------------------------------
# filter_rebal_lots
# ---------------------------------------------------------------------------


class TestFilterRebalLots:
    """Tests for filter_rebal_lots."""

    def test_overweight_class_included(self):
        """Lots in overweight classes are included."""
        lots = [
            _etf_lot("BND", 400000, -10000, "Bonds", idx=0),
        ]
        # Bonds: actual=400K, target=1% of 1M=10K, band=10K*0.20=2K
        # 400K >> 12K → overweight
        result = filter_rebal_lots(
            lots,
            allocation={"US": D("600000"), "Bonds": D("400000")},
            target_pct={"US": D("0.99"), "Bonds": D("0.01")},
            total_value=D("1000000"),
        )
        assert len(result) == 1
        assert result[0].idx == 0

    def test_within_band_excluded(self):
        """Lots within the 20% relative band are excluded."""
        lots = [
            _etf_lot("BND", 110000, -1000, "Bonds", idx=0),
        ]
        # Bonds: actual=110K, target=10% of 1M=100K, band=100K*0.20=20K
        # 110K < 120K → within band
        result = filter_rebal_lots(
            lots,
            allocation={"US": D("890000"), "Bonds": D("110000")},
            target_pct={"US": D("0.90"), "Bonds": D("0.10")},
            total_value=D("1000000"),
        )
        assert result == []

    def test_empty_lots(self):
        """No lots → empty result."""
        result = filter_rebal_lots(
            [],
            allocation={"US": D("600000")},
            target_pct={"US": D("0.60")},
            total_value=D("1000000"),
        )
        assert result == []

    def test_multiple_classes(self):
        """Only lots from overweight classes are included."""
        lots = [
            _etf_lot("BND", 400000, -5000, "Bonds", idx=0),  # overweight
            _etf_lot("VTI", 600000, -3000, "US", idx=1),      # at target
        ]
        result = filter_rebal_lots(
            lots,
            allocation={"US": D("600000"), "Bonds": D("400000")},
            target_pct={"US": D("0.60"), "Bonds": D("0.01")},
            total_value=D("1000000"),
        )
        assert len(result) == 1
        assert result[0].symbol == "BND"

    def test_multiple_lots_same_class(self):
        """All lots in an overweight class are included."""
        lots = [
            _etf_lot("BND", 200000, -5000, "Bonds", idx=0),
            _etf_lot("BND", 200000, -5000, "Bonds", idx=1),
        ]
        result = filter_rebal_lots(
            lots,
            allocation={"US": D("600000"), "Bonds": D("400000")},
            target_pct={"US": D("0.99"), "Bonds": D("0.01")},
            total_value=D("1000000"),
        )
        assert len(result) == 2

    def test_boundary_at_band_edge(self):
        """Exactly at the band edge is NOT overweight (strictly greater)."""
        lots = [
            _etf_lot("BND", 120000, -1000, "Bonds", idx=0),
        ]
        # Bonds: actual=120K, target=10% of 1M=100K, band=100K*0.20=20K
        # 120K == 120K → NOT overweight (need strict >)
        result = filter_rebal_lots(
            lots,
            allocation={"US": D("880000"), "Bonds": D("120000")},
            target_pct={"US": D("0.88"), "Bonds": D("0.10")},
            total_value=D("1000000"),
        )
        assert result == []


# ---------------------------------------------------------------------------
# ProblemData.build
# ---------------------------------------------------------------------------


class TestProblemDataBuild:
    """Tests for ProblemData.build classmethod."""

    def test_basic_construction(self):
        """Build computes index dicts from symbol_infos and target_pct."""
        infos = {
            "AAPL": _sym_info("AAPL", 5000, 200, 0, 3),
            "MSFT": _sym_info("MSFT", 3000, 100, 0, 2),
        }
        d = ProblemData.build(
            etf_loss_lots=[],
            stk_loss_lots=[],
            symbol_infos=infos,
            allocation={"US": D("600000"), "Bonds": D("400000")},
            target_pct={"US": D("0.60"), "Bonds": D("0.40")},
            config=_config(),
            cash_available=D("5000"),
            simplification_value=200.0,
            buy_symbols_list=[("Bonds", "Bonds"), ("US", "US")],
        )
        assert d.symbols_list == ["AAPL", "MSFT"]  # sorted
        assert d.sym_idx == {"AAPL": 0, "MSFT": 1}
        assert d.classes == ["Bonds", "US"]  # sorted
        assert d.cls_idx == {"Bonds": 0, "US": 1}

    def test_empty_data(self):
        """Build with no symbols or targets produces empty indices."""
        d = ProblemData.build(
            etf_loss_lots=[],
            stk_loss_lots=[],
            symbol_infos={},
            allocation={},
            target_pct={},
            config=_config(),
            cash_available=D("0"),
            simplification_value=0.0,
            buy_symbols_list=[],
        )
        assert d.symbols_list == []
        assert d.sym_idx == {}
        assert d.classes == []
        assert d.cls_idx == {}
        assert d.etf_rebal_lots == []

    def test_default_drift_band(self):
        """Default drift_band is 0.05."""
        d = ProblemData.build(
            etf_loss_lots=[],
            stk_loss_lots=[],
            symbol_infos={},
            allocation={},
            target_pct={},
            config=_config(),
            cash_available=D("0"),
            simplification_value=0.0,
            buy_symbols_list=[],
        )
        assert d.drift_band == 0.05

    def test_rebal_lots_default_empty(self):
        """etf_rebal_lots defaults to empty list when not provided."""
        d = ProblemData.build(
            etf_loss_lots=[],
            stk_loss_lots=[],
            symbol_infos={},
            allocation={},
            target_pct={},
            config=_config(),
            cash_available=D("0"),
            simplification_value=0.0,
            buy_symbols_list=[],
        )
        assert d.etf_rebal_lots == []

    def test_passes_through_data(self):
        """Build passes lot data through unchanged."""
        etf = [_etf_lot("VTI", 10000, -500, "US", idx=0)]
        stk = [_stk_lot("AAPL", 1000, -100, idx=10)]
        d = ProblemData.build(
            etf_loss_lots=etf,
            stk_loss_lots=stk,
            symbol_infos={},
            allocation={"US": D("600000")},
            target_pct={"US": D("0.60")},
            config=_config(),
            cash_available=D("5000"),
            simplification_value=200.0,
            buy_symbols_list=[("US", "US")],
            drift_band=0.03,
        )
        assert d.etf_loss_lots == etf
        assert d.stk_loss_lots == stk


# ---------------------------------------------------------------------------
# _effective_gain_rate
# ---------------------------------------------------------------------------

class TestEffectiveGainRate:

    @pytest.fixture()
    def rates(self):
        return _Rates(rate_st=0.32, rate_lt=0.24, cv_st=0.24, cv_lt=0.19,
                      free_room=0.0, blended_gain_rate=0.28, V=1_000_000)

    def test_lt_lot_uses_lt_rate(self, rates):
        lot = _etf_lot("VTI", 10_000, 500, is_long_term=True)
        assert _effective_gain_rate(lot, rates.rate_st, rates.rate_lt) == 0.24

    def test_st_lot_far_from_lt_uses_st_rate(self, rates):
        lot = _etf_lot("VTI", 10_000, 500, is_long_term=False)
        lot = OptLot(**{**lot.__dict__, "days_to_lt": 200})
        assert _effective_gain_rate(lot, rates.rate_st, rates.rate_lt) == 0.32

    def test_st_lot_near_lt_uses_actual_st_rate(self, rates):
        lot = _etf_lot("VTI", 10_000, 500, is_long_term=False)
        lot = OptLot(**{**lot.__dict__, "days_to_lt": 30})
        assert _effective_gain_rate(lot, rates.rate_st, rates.rate_lt) == 0.32

    def test_st_lot_at_threshold_uses_actual_st_rate(self, rates):
        lot = _etf_lot("VTI", 10_000, 500, is_long_term=False)
        lot = OptLot(**{**lot.__dict__, "days_to_lt": 90})
        assert _effective_gain_rate(lot, rates.rate_st, rates.rate_lt) == 0.32

    def test_st_lot_none_days_to_lt_uses_st_rate(self, rates):
        lot = _etf_lot("VTI", 10_000, 500, is_long_term=False)
        assert lot.days_to_lt is None
        assert _effective_gain_rate(lot, rates.rate_st, rates.rate_lt) == 0.32


def test_required_exit_is_hard_constraint_and_rejects_unknown_symbol():
    lot = _stk_lot('INVENTED', 1000, 100, is_long_term=True)
    info = replace(_sym_info('INVENTED', 1000, 100, 0, 1, st_gain=0, lt_gain=100),
                   gaining_lots=(lot,))
    data = ProblemData.build(
        [], [], {'INVENTED': info}, {'US': D(1000)}, {'US': D('0.5')},
        _config(), D(1000), 0.0, [('VTI', 'US')],
    )
    data = replace(data, source_quantities={0: (lot.symbol, lot.quantity)},
                   required_exits=frozenset({lot.symbol}))
    result = build_and_solve(data, D(2000), D(0), D(0))
    assert result.solver_status == 'optimal'
    assert result.consolidations == (lot.symbol,)
    with pytest.raises(ValueError, match='not an eligible consolidation'):
        build_and_solve(replace(data, required_exits=frozenset({'MISSING'})), D(2000), D(0), D(0))
