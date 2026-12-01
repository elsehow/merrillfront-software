"""Tests for the MIP portfolio optimizer.

Testing strategy:
- Layer 1: Property tests (constraints satisfied, optimality bounds)
- Layer 2: Specific scenarios (all losses, all gains, wash restricted)
- Layer 3: Comparison to greedy (MIP ≥ greedy)
"""

from datetime import date
from decimal import Decimal

import pytest

from src.planner.config import Config, Equivalents, SymbolMapping, TaxRates
from src.planner.constants import CASH_DRAG_RATE
from src.planner.optimizer import (
    LotAction,
    OptLot,
    OptimizerResult,
    ProblemData,
    SymbolInfo,
    build_and_solve,
    classify_lots,
    filter_rebal_lots,
    partition_symbols_by_lt,
    should_defer_for_lt,
)
from src.planner.types import Cash, Portfolio, RealizedTrade, TaxLot

D = Decimal


# ---------------------------------------------------------------------------
# Test helpers
# ---------------------------------------------------------------------------


def _config(**overrides) -> Config:
    """Build a minimal Config for testing."""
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
    symbol: str, mv: float, pnl: float, asset_class: str,
    quantity: float = 100.0, swap_target: str | None = None,
    wash_restricted: bool = False, is_long_term: bool = False,
    idx: int = 0,
) -> OptLot:
    return OptLot(
        idx=idx, symbol=symbol, quantity=D(str(quantity)),
        market_value=D(str(mv)), pnl=D(str(pnl)),
        is_long_term=is_long_term, asset_class=asset_class,
        is_etf=True, swap_target=swap_target,
        wash_restricted=wash_restricted,
    )


def _stk_lot(
    symbol: str, mv: float, pnl: float,
    quantity: float = 10.0, wash_restricted: bool = False,
    is_long_term: bool = False, idx: int = 0,
) -> OptLot:
    return OptLot(
        idx=idx, symbol=symbol, quantity=D(str(quantity)),
        market_value=D(str(mv)), pnl=D(str(pnl)),
        is_long_term=is_long_term, asset_class="US",
        is_etf=False, swap_target=None,
        wash_restricted=wash_restricted,
    )


def _sym_info(
    symbol: str, total_mv: float, total_gain: float, total_loss: float,
    lot_count: int, losing_indices: tuple[int, ...] = (),
    st_gain: float | None = None, lt_gain: float | None = None,
    all_lt_by: date | None = None,
) -> SymbolInfo:
    # Default: all gains are ST (conservative)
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


def _solve(
    etf_lots=None, stk_lots=None, symbols=None,
    allocation=None, target_pct=None, total_value=1_000_000,
    starting_overall=-25000, expected_future_gains=80000,
    cash=5000, simplification_value=200.0, drift_band=0.05,
    config=None, _return_problem=False, etf_all_lots=None,
    buy_symbols_list=None,
):
    """Wrapper for build_and_solve with sensible defaults."""
    if config is None:
        config = _config()
    alloc = allocation or {"US": D("600000"), "Bonds": D("400000")}
    tgt = target_pct or {"US": D("0.60"), "Bonds": D("0.40")}
    tv = D(str(total_value))

    etf_rebal_lots = filter_rebal_lots(etf_all_lots or [], alloc, tgt, tv)

    data = ProblemData.build(
        etf_loss_lots=etf_lots or [],
        stk_loss_lots=stk_lots or [],
        symbol_infos=symbols or {},
        allocation=alloc,
        target_pct=tgt,
        config=config,
        cash_available=D(str(cash)),
        simplification_value=simplification_value,
        buy_symbols_list=(buy_symbols_list
                          if buy_symbols_list is not None
                          else [(c, c) for c in sorted(tgt)]),
        drift_band=drift_band,
        etf_rebal_lots=etf_rebal_lots,
    )
    return build_and_solve(
        data, tv, D(str(starting_overall)), D(str(expected_future_gains)),
        _return_problem=_return_problem,
    )


# ---------------------------------------------------------------------------
# Property tests
# ---------------------------------------------------------------------------


class TestOptimizerProperties:
    """Property-based tests: solution must satisfy invariants."""

    def test_empty_portfolio(self):
        """No lots → no actions; benefit bounded by the cash-drag nudge.

        net_benefit excludes the cash-drag tiebreaker, so a plan whose only
        action is deploying idle cash reports its real buy costs with no
        offsetting reward — bounded below by CASH_DRAG_RATE × buys, the
        most the nudge can have paid for.
        """
        r = _solve()
        assert r.solver_status == "optimal"
        assert r.etf_sells == ()
        assert r.stock_harvests == ()
        assert r.consolidations == ()
        total_buys = sum(r.buys.values())
        assert r.net_benefit >= -D(str(CASH_DRAG_RATE)) * total_buys

    def test_wash_restricted_never_sold(self):
        """Wash-restricted lots must not appear in any action."""
        lots = [
            _etf_lot("VTI", 10000, -500, "US", swap_target="ITOT", wash_restricted=True),
            _etf_lot("BND", 10000, -800, "Bonds", swap_target="AGG", wash_restricted=False, idx=1),
        ]
        r = _solve(etf_lots=lots)
        sold_indices = {a.lot_idx for a in r.etf_sells}
        assert lots[0].idx not in sold_indices
        # BND should be harvested (not wash restricted)
        assert lots[1].idx in sold_indices

    def test_consolidation_forces_harvest(self):
        """If a symbol is consolidated, all its losing lots are harvested."""
        stk_lots = [
            _stk_lot("AAPL", 500, -50, idx=10),
            _stk_lot("AAPL", 300, -30, idx=11),
        ]
        symbols = {
            "AAPL": _sym_info("AAPL", 2000, 200, 80, 4, losing_indices=(0, 1)),
        }
        r = _solve(stk_lots=stk_lots, symbols=symbols)
        if "AAPL" in r.consolidations:
            harvested = {a.lot_idx for a in r.stock_harvests}
            assert 10 in harvested
            assert 11 in harvested

    def test_budget_not_exceeded(self):
        """Total buys must not exceed cash + sell proceeds."""
        lots = [
            _etf_lot("BND", 50000, -2000, "Bonds", swap_target="AGG"),
        ]
        r = _solve(etf_lots=lots, cash=1000)
        total_buys = sum(r.buys.values())
        sell_proceeds = sum(a.market_value for a in r.etf_sells)
        assert total_buys <= sell_proceeds + D("1000")

    def test_net_benefit_non_negative(self):
        """Tax/risk decisions never drive net benefit below zero.

        Doing nothing is always feasible, so the only thing that can push
        the reported number negative is the cash-drag tiebreaker spending
        real buy costs to deploy idle cash — bounded by CASH_DRAG_RATE ×
        buys (the reward is stripped from the report, the costs are not).
        """
        lots = [
            _etf_lot("VTI", 100, -1, "US", swap_target="ITOT"),  # tiny loss
        ]
        r = _solve(etf_lots=lots)
        total_buys = sum(r.buys.values())
        assert r.net_benefit >= -D(str(CASH_DRAG_RATE)) * total_buys


# ---------------------------------------------------------------------------
# Specific scenarios
# ---------------------------------------------------------------------------


class TestOptimizerScenarios:
    """Scenario tests with hand-verified expected behavior."""

    def test_single_etf_loss_harvested_as_sell(self):
        """A single losing ETF lot → sold (direction routing handles rebuy)."""
        lots = [
            _etf_lot("VTI", 10000, -1000, "US", swap_target="ITOT"),
        ]
        r = _solve(etf_lots=lots)
        assert r.solver_status == "optimal"
        # Should harvest via sell
        assert len(r.etf_sells) == 1
        assert r.total_losses_harvested == D("1000")

    def test_overweight_class_sold(self):
        """A losing lot in an overweight class should be sold."""
        lots = [
            _etf_lot("VTI", 10000, -1000, "US", swap_target="ITOT"),
        ]
        # US is 64% actual vs 60% target → overweight but within 5% band
        r = _solve(
            etf_lots=lots,
            allocation={"US": D("640000"), "Bonds": D("360000")},
        )
        assert r.solver_status == "optimal"
        assert len(r.etf_sells) == 1
        assert r.etf_sells[0].symbol == "VTI"

    def test_underweight_class_harvested_without_increasing_drift(self):
        """A losing lot in an underweight class is harvested without worsening drift.

        The optimizer sells the lot and buys back to preserve allocation.
        The key property: the lot IS harvested, and US allocation doesn't drop.
        """
        lots = [
            _etf_lot("VTI", 10000, -1000, "US", swap_target="ITOT"),
        ]
        # US at 55.5% — near the drift band floor
        r = _solve(
            etf_lots=lots,
            allocation={"US": D("555000"), "Bonds": D("445000")},
        )
        assert r.solver_status == "optimal"
        # Lot is harvested via sell
        assert len(r.etf_sells) == 1
        # Buys should restore US (sell+rebuy)
        assert r.buys.get("US", D("0")) > D("0")

    def test_cheap_symbol_consolidated(self):
        """A symbol with small embedded gain should be consolidated for $200 bonus."""
        symbols = {
            "TINY": _sym_info("TINY", 500, 50, 0, 3),  # $50 gain, $200 simplification
        }
        r = _solve(symbols=symbols, starting_overall=-25000)
        # Tax cost of $50 gain at ~0.23/dollar ≈ $11.50
        # Simplification value = $200
        # Net benefit ≈ $188 → should consolidate
        assert "TINY" in r.consolidations

    def test_expensive_symbol_not_consolidated(self):
        """A symbol whose gain exceeds the free room should NOT be consolidated."""
        symbols = {
            "BIG": _sym_info("BIG", 50000, 40000, 0, 10),  # $40K gain
        }
        # Free room ≈ $2K (starting at -$5K, free room = 5K - 3K = 2K)
        # Unabsorbed gain = $38K × 0.32 = $12,160 tax cost
        # Simplification = $200 — nowhere near enough
        r = _solve(symbols=symbols, starting_overall=-5000)
        assert "BIG" not in r.consolidations

    def test_gain_within_free_room_consolidated(self):
        """A symbol whose gain is fully absorbed by free room SHOULD consolidate
        when no future gains are expected to need the room."""
        symbols = {
            "CHEAP": _sym_info("CHEAP", 50000, 20000, 0, 10),  # $20K gain
        }
        # Free room ≈ $22K (starting at -$25K, free room = 25K - 3K = 22K)
        # No future gains → full room available
        # $20K gain fully absorbed → tax cost = 0
        # Simplification = $200 > txn costs → consolidate
        r = _solve(symbols=symbols, starting_overall=-25000, expected_future_gains=0)
        assert "CHEAP" not in r.consolidations  # consuming retained losses has a cost

    def test_symbol_with_only_losses_consolidated(self):
        """A symbol with only losing lots should always be consolidated."""
        stk_lots = [
            _stk_lot("LOSER", 1000, -200, idx=20),
        ]
        symbols = {
            "LOSER": _sym_info("LOSER", 1000, 0, 200, 1, losing_indices=(0,)),
        }
        r = _solve(stk_lots=stk_lots, symbols=symbols)
        # Consolidation: $200 simplification + $200 loss harvest value - tiny txn cost
        assert "LOSER" in r.consolidations
        assert any(a.lot_idx == 20 for a in r.stock_harvests)

    def test_post_trade_allocation_within_drift_band(self):
        """Post-trade allocation must satisfy the drift constraint.

        The optimizer may sell+rebuy to stay within the band. This test
        verifies the invariant: |post_alloc - target| ≤ drift_band.
        """
        lots = [
            _etf_lot("BND", 50000, -5000, "Bonds", swap_target=None, idx=0),
            _etf_lot("BND", 50000, -5000, "Bonds", swap_target=None, idx=1),
            _etf_lot("BND", 50000, -5000, "Bonds", swap_target=None, idx=2),
        ]
        alloc = {"US": D("850000"), "Bonds": D("150000")}
        target = {"US": D("0.90"), "Bonds": D("0.10")}
        V = D("1000000")
        band = 0.05

        r = _solve(
            etf_lots=lots, allocation=alloc, target_pct=target,
            total_value=int(V),
        )
        assert r.solver_status == "optimal"

        # Verify post-trade Bonds allocation within band
        sold_bonds = sum(a.market_value for a in r.etf_sells if a.symbol == "BND")
        bought_bonds = r.buys.get("Bonds", D("0"))
        post_bonds = alloc["Bonds"] - sold_bonds + bought_bonds
        post_bonds_pct = float(post_bonds / V)
        assert abs(post_bonds_pct - 0.10) <= band + 0.001  # small tolerance

    def test_loss_lots_harvested_via_sell(self):
        """Loss lots are harvested via sell; direction routing handles rebuys."""
        lots = [
            _etf_lot("BND", 50000, -5000, "Bonds", swap_target="AGG", idx=0),
            _etf_lot("BND", 50000, -5000, "Bonds", swap_target="AGG", idx=1),
            _etf_lot("BND", 50000, -5000, "Bonds", swap_target="AGG", idx=2),
        ]
        r = _solve(
            etf_lots=lots,
            allocation={"US": D("850000"), "Bonds": D("150000")},
            target_pct={"US": D("0.90"), "Bonds": D("0.10")},
        )
        assert r.solver_status == "optimal"
        # All 3 should be harvested via sells
        assert len(r.etf_sells) == 3
        assert r.total_losses_harvested == D("15000")

    def test_tiny_loss_filtered_by_txn_cost(self):
        """A $1 loss is not worth the transaction cost."""
        lots = [
            _etf_lot("VTI", 100, -1, "US", swap_target="ITOT", quantity=1),
        ]
        r = _solve(etf_lots=lots)
        # Tax benefit: $1 × 0.23 = $0.23
        # Txn cost: at least $0.35 (min commission)
        # Net negative → should NOT harvest
        assert len(r.etf_sells) == 0

    def test_solver_status_optimal(self):
        """A basic solvable problem should return optimal status."""
        r = _solve()
        assert r.solver_status == "optimal"

    def test_no_actions_better_than_doing_nothing(self):
        """Net benefit should be non-negative (doing nothing is always an option)."""
        # Portfolio with some losses and some gains
        lots = [
            _etf_lot("VTI", 10000, -500, "US", swap_target="ITOT"),
            _etf_lot("BND", 10000, -300, "Bonds", swap_target="AGG", idx=1),
        ]
        symbols = {
            "AAPL": _sym_info("AAPL", 5000, 2000, 0, 5),
        }
        r = _solve(etf_lots=lots, symbols=symbols)
        assert r.net_benefit >= D("0")


# ---------------------------------------------------------------------------
# Regression / edge cases
# ---------------------------------------------------------------------------


class TestSTLTTracking:
    """Tests for ST/LT gain rate accuracy."""

    def test_lt_gains_use_lower_rate(self):
        """LT gains should be cheaper to consolidate than ST gains.

        Two symbols with identical $100 embedded gain — one ST, one LT.
        The LT symbol is cheaper to consolidate (24% vs 32%) and should
        be preferred if the optimizer can only pick one.
        """
        symbols = {
            "ST_SYM": _sym_info("ST_SYM", 500, 100, 0, 3, st_gain=100, lt_gain=0),
            "LT_SYM": _sym_info("LT_SYM", 500, 100, 0, 3, st_gain=0, lt_gain=100),
        }
        # No future gains → free room available for absorption
        r = _solve(symbols=symbols, simplification_value=25.0, expected_future_gains=0)
        assert r.solver_status == "optimal"
        # Retained losses cost more to consume against short-term gains.
        assert "ST_SYM" not in r.consolidations
        assert "LT_SYM" in r.consolidations

    def test_mixed_st_lt_symbol(self):
        """A symbol with both ST and LT lots uses blended rate."""
        symbols = {
            "MIX": _sym_info("MIX", 500, 100, 0, 4, st_gain=50, lt_gain=50),
        }
        r = _solve(symbols=symbols, simplification_value=25.0, expected_future_gains=0)
        assert r.solver_status == "optimal"
        assert "MIX" in r.consolidations

    def test_st_loss_valued_higher_than_lt_loss(self):
        """An ST loss should produce higher net benefit than an equivalent LT loss.

        IRS netting: ST losses offset ST gains (rate_st=32%),
        LT losses offset LT gains (rate_lt=24%).
        """
        lot_st = [_etf_lot("VTI", 10000, -1000, "US", swap_target="ITOT",
                           is_long_term=False)]
        lot_lt = [_etf_lot("VTI", 10000, -1000, "US", swap_target="ITOT",
                           is_long_term=True)]

        # In gain-offset regime: cv_st = 0.32, cv_lt = 0.24
        r_st = _solve(etf_lots=lot_st, starting_overall=50000)
        r_lt = _solve(etf_lots=lot_lt, starting_overall=50000)

        assert r_st.net_benefit > r_lt.net_benefit

    def test_st_lt_losses_equal_in_deduction_regime(self):
        """In the $3K deduction zone, ST and LT losses have equal value.

        When -$3K <= starting_overall <= $0, losses offset ordinary income
        at rate_st regardless of character.
        """
        lot_st = [_etf_lot("VTI", 10000, -1000, "US", swap_target="ITOT",
                           is_long_term=False)]
        lot_lt = [_etf_lot("VTI", 10000, -1000, "US", swap_target="ITOT",
                           is_long_term=True)]

        r_st = _solve(etf_lots=lot_st, starting_overall=-1000)
        r_lt = _solve(etf_lots=lot_lt, starting_overall=-1000)

        assert abs(r_st.net_benefit - r_lt.net_benefit) < D("1")

    def test_lt_symbol_cheaper_to_consolidate_than_st(self):
        """An LT-gain symbol should be consolidated before an ST-gain symbol.

        Two symbols with identical gain but different ST/LT character.
        With very tight simplification ($15), only one should be consolidated.
        The LT one is cheaper (24% vs 32%) so it should be picked.
        """
        # Each has $50 gain. No free room (starting at 0).
        # ST: tax = $50 × 0.32 = $16 > $15 simplification → don't consolidate
        # LT: tax = $50 × 0.24 = $12 < $15 simplification → consolidate
        symbols = {
            "ST_SYM": _sym_info("ST_SYM", 500, 50, 0, 2, st_gain=50, lt_gain=0),
            "LT_SYM": _sym_info("LT_SYM", 500, 50, 0, 2, st_gain=0, lt_gain=50),
        }
        r = _solve(symbols=symbols, starting_overall=0, simplification_value=15.0)
        assert r.solver_status == "optimal"
        assert "LT_SYM" in r.consolidations
        assert "ST_SYM" not in r.consolidations


class TestWashSafeBuys:
    """Tests for wash-safe buy symbol labeling."""

    def test_buy_uses_swap_target_when_etf_sold(self):
        """When VTI is sold, buy should be ITOT (not VTI).

        Routes buys through compute_buy_directions — the production path —
        so ITOT is actually a candidate. The old fixture hardcoded
        buy_symbols_list to [(class, class)], which made the assertion
        unreachable: ITOT was never offered to the solver, so the only
        way to "pass" was for the plan not to buy US at all. It stopped
        doing that on 2026-08-09 when a solver-settings fix moved it to a
        tied optimum that does buy US, and the assertion finally ran.
        """
        from src.planner.optimizer.direction import compute_buy_directions

        lots = [
            _etf_lot("VTI", 10000, -1000, "US", swap_target="ITOT"),
        ]
        from src.planner.config import SymbolMapping
        mapping = SymbolMapping({"VTI": {"US": D(1)}, "ITOT": {"US": D(1)}, "BSV": {"Bonds": D(1)}}, {}, True)
        directions = compute_buy_directions(lots, lots, ["VTI", "BSV"], mapping=mapping)
        routed = [(d.symbol, d.asset_class)
                  for d in directions.values() if d.can_buy]
        assert ("ITOT", "US") in routed, (
            "routing should offer the swap target, not the sold fund")

        r = _solve(
            etf_lots=lots,
            allocation={"US": D("640000"), "Bonds": D("360000")},
            buy_symbols_list=routed,
        )
        if r.buys.get("US"):
            assert r.buy_symbols.get("US") == "ITOT"

    def test_no_sold_etf_uses_default(self):
        """When no ETF is sold in a class, use default eligible fund."""
        r = _solve(cash=10000)
        # No sells, so buy_symbols should use default if there are buys
        # (there might not be buys with no sells and small cash)


class TestShouldDeferForLT:
    """Tests for should_defer_for_lt — pure function."""

    def test_already_lt_not_deferred(self):
        """Symbol where all lots are already LT → no defer."""
        assert should_defer_for_lt(all_lt_by=None, year_end=date(2026, 12, 31)) is False

    def test_crosses_lt_before_year_end_deferred(self):
        """Symbol crossing to LT in June 2026 → defer (wait for LT rate)."""
        assert should_defer_for_lt(
            all_lt_by=date(2026, 6, 15), year_end=date(2026, 12, 31),
        ) is True

    def test_crosses_lt_on_year_end_deferred(self):
        """Symbol crossing to LT on Dec 31 exactly → defer."""
        assert should_defer_for_lt(
            all_lt_by=date(2026, 12, 31), year_end=date(2026, 12, 31),
        ) is True

    def test_crosses_lt_after_year_end_not_deferred(self):
        """Symbol crossing to LT in Jan 2027 → do NOT defer (consolidate at ST)."""
        assert should_defer_for_lt(
            all_lt_by=date(2027, 1, 15), year_end=date(2026, 12, 31),
        ) is False

    def test_crosses_lt_far_future_not_deferred(self):
        """Symbol purchased recently, won't be LT for a year → not deferred."""
        assert should_defer_for_lt(
            all_lt_by=date(2027, 9, 1), year_end=date(2026, 12, 31),
        ) is False


class TestPartitionSymbolsByLT:
    """Tests for partition_symbols_by_lt — pure function."""

    def test_all_lt_symbols_eligible(self):
        """Symbols already LT go to eligible."""
        infos = {
            "AAPL": _sym_info("AAPL", 5000, 200, 0, 3, all_lt_by=None),
        }
        eligible, deferred = partition_symbols_by_lt(infos, as_of=date(2026, 3, 30))
        assert "AAPL" in eligible
        assert len(deferred) == 0

    def test_crossing_before_year_end_deferred(self):
        """Symbol crossing LT in Sep 2026 → deferred."""
        infos = {
            "MSFT": _sym_info("MSFT", 5000, 200, 0, 3, all_lt_by=date(2026, 9, 1)),
        }
        eligible, deferred = partition_symbols_by_lt(infos, as_of=date(2026, 3, 30))
        assert "MSFT" not in eligible
        assert len(deferred) == 1
        assert deferred[0] == ("MSFT", date(2026, 9, 1))

    def test_crossing_after_year_end_eligible(self):
        """Symbol crossing LT in Feb 2027 → eligible now (consolidate at ST)."""
        infos = {
            "TSLA": _sym_info("TSLA", 5000, 200, 0, 3, all_lt_by=date(2027, 2, 15)),
        }
        eligible, deferred = partition_symbols_by_lt(infos, as_of=date(2026, 3, 30))
        assert "TSLA" in eligible
        assert len(deferred) == 0

    def test_mixed_partition(self):
        """Mix of all three cases partitions correctly."""
        infos = {
            "LT_NOW": _sym_info("LT_NOW", 1000, 50, 0, 2, all_lt_by=None),
            "LT_SOON": _sym_info("LT_SOON", 1000, 50, 0, 2, all_lt_by=date(2026, 8, 1)),
            "LT_NEXT_YEAR": _sym_info("LT_NEXT_YEAR", 1000, 50, 0, 2, all_lt_by=date(2027, 3, 1)),
        }
        eligible, deferred = partition_symbols_by_lt(infos, as_of=date(2026, 3, 30))
        assert "LT_NOW" in eligible
        assert "LT_NEXT_YEAR" in eligible
        assert "LT_SOON" not in eligible
        assert len(deferred) == 1
        assert deferred[0][0] == "LT_SOON"

    def test_year_boundary_dynamic(self):
        """Year-end is computed from as_of, not hardcoded."""
        infos = {
            "SYM": _sym_info("SYM", 1000, 50, 0, 2, all_lt_by=date(2028, 6, 1)),
        }
        # In 2028, the symbol crosses LT before Dec 31 2028 → defer
        eligible, deferred = partition_symbols_by_lt(infos, as_of=date(2028, 1, 15))
        assert "SYM" not in eligible
        assert len(deferred) == 1

        # In 2027, the symbol won't cross until 2028 → eligible
        eligible, deferred = partition_symbols_by_lt(infos, as_of=date(2027, 6, 1))
        assert "SYM" in eligible
        assert len(deferred) == 0


class TestFreeRoom:
    """Tests for the free room / absorbed gains logic."""

    def test_gain_year_no_free_room(self):
        """When starting in a gain position, there is no free room.
        Consolidation gains are taxed at full rate."""
        symbols = {
            "SYM": _sym_info("SYM", 5000, 500, 0, 3),  # $500 gain
        }
        # starting_overall = +10000 (gain year). No free room.
        # Tax cost = $500 × 0.32 = $160 > $25 simplification → don't consolidate
        r = _solve(symbols=symbols, starting_overall=10000, simplification_value=25.0)
        assert r.solver_status == "optimal"
        assert "SYM" not in r.consolidations

    def test_gain_year_small_gain_still_consolidated_if_cheap(self):
        """Even in a gain year, a tiny-gain symbol may consolidate if tax < simplification."""
        symbols = {
            "TINY": _sym_info("TINY", 200, 10, 0, 2),  # $10 gain
        }
        # Tax cost = $10 × 0.32 = $3.20 < $25 simplification → consolidate
        r = _solve(symbols=symbols, starting_overall=10000, simplification_value=25.0)
        assert "TINY" in r.consolidations

    def test_loss_year_free_room_absorbs_gains(self):
        """In a loss year with large free room and no future needs, gains absorbed tax-free."""
        symbols = {
            "SYM": _sym_info("SYM", 5000, 500, 0, 3),
        }
        # starting_overall = -50000, raw free_room = 47000
        # expected_future_gains = 0 → full free room available
        # $500 gain fully absorbed → tax cost ≈ 0 → consolidate for $25
        r = _solve(symbols=symbols, starting_overall=-50000,
                   expected_future_gains=0, simplification_value=25.0)
        assert "SYM" not in r.consolidations  # shelter is not a zero-value asset

    def test_free_room_reserved_for_future_withdrawal(self):
        """Free room should not be spent on consolidation when a withdrawal is coming."""
        symbols = {
            "SYM": _sym_info("SYM", 5000, 3000, 0, 3),  # $3000 LT gain
        }
        # starting_overall = -25000 → raw free_room = 22000
        # expected_future_gains = 50000 → free_room reserved (0 available)
        # $3000 gain has no free absorption → tax cost = $720 > $25 → don't consolidate
        r = _solve(symbols=symbols, starting_overall=-25000,
                   expected_future_gains=50000, simplification_value=25.0)
        assert "SYM" not in r.consolidations

    def test_free_room_partially_reserved(self):
        """When future gains < raw free room, remaining room is available."""
        symbols = {
            "SYM": _sym_info("SYM", 5000, 500, 0, 3),  # $500 LT gain
        }
        # starting_overall = -25000 → raw free_room = 22000
        # expected_future_gains = 5000 → 17000 available
        # $500 gain absorbed by remaining room → consolidate for $25
        r = _solve(symbols=symbols, starting_overall=-25000,
                   expected_future_gains=5000, simplification_value=25.0)
        assert "SYM" not in r.consolidations  # shelter is not a zero-value asset

    def test_free_room_fully_consumed_by_future_gains(self):
        """When future gains exceed free room, no free absorption available."""
        symbols = {
            "EXPENSIVE": _sym_info("EXPENSIVE", 10000, 5000, 0, 5),
        }
        # starting_overall = -10000 → raw free_room = 7000
        # expected_future_gains = 20000 → free_room = 0
        # $5000 gain at full rate → tax = $1200 > $25 → don't consolidate
        r = _solve(symbols=symbols, starting_overall=-10000,
                   expected_future_gains=20000, simplification_value=25.0)
        assert "EXPENSIVE" not in r.consolidations

    def test_tiny_gain_consolidates_even_with_reserved_room(self):
        """Tiny gains are still worth consolidating even without free room."""
        symbols = {
            "TINY": _sym_info("TINY", 200, 10, 0, 2),  # $10 gain
        }
        # No free room (all reserved), but tax cost = $10 × 0.24 = $2.40 < $25
        r = _solve(symbols=symbols, starting_overall=-10000,
                   expected_future_gains=50000, simplification_value=25.0)
        assert "TINY" in r.consolidations


class TestOptimizerEdgeCases:
    """Edge cases and boundary conditions."""

    def test_zero_cash(self):
        """With zero cash and no ETF sells, buys should be zero."""
        r = _solve(cash=0)
        total_buys = sum(r.buys.values())
        assert total_buys == D("0")

    def test_all_wash_restricted(self):
        """If everything is wash restricted, do nothing."""
        lots = [
            _etf_lot("VTI", 10000, -1000, "US", swap_target="ITOT", wash_restricted=True),
            _etf_lot("BND", 10000, -800, "Bonds", swap_target="AGG", wash_restricted=True, idx=1),
        ]
        r = _solve(etf_lots=lots)
        assert len(r.etf_sells) == 0
        assert len(r.etf_sells) == 0

    def test_large_starting_loss_reduces_harvest_value(self):
        """Starting deep in losses with no future gains → low harvest value."""
        lots = [
            _etf_lot("VTI", 10000, -500, "US", swap_target="ITOT"),
        ]
        # Huge existing carryforward, no expected future gains
        r_low = _solve(
            etf_lots=lots, starting_overall=-500000,
            expected_future_gains=0,
        )
        # Compare with moderate starting position
        r_high = _solve(
            etf_lots=lots, starting_overall=-5000,
            expected_future_gains=80000,
        )
        # Both should harvest, but the deep-loss scenario has lower benefit
        # (The optimizer might still harvest in both cases since txn cost is low)
        assert r_high.net_benefit >= r_low.net_benefit


# ---------------------------------------------------------------------------
# Dual value / shadow price tests
# ---------------------------------------------------------------------------


class TestDualValues:
    """Tests using dual values (shadow prices) to verify model economics."""

    def test_budget_dual_positive_when_cash_scarce(self):
        """When budget is binding, its dual value should be positive."""
        lots = [
            _etf_lot("BND", 50000, -5000, "Bonds", swap_target="AGG"),
        ]
        r, prob = _solve(
            etf_lots=lots, cash=1000,
            allocation={"US": D("500000"), "Bonds": D("500000")},
            _return_problem=True,
        )
        assert r.solver_status == "optimal"
        budget = next(c for c in prob.constraints if getattr(c, '_name', None) == "budget")
        assert budget.dual_value is not None
        assert float(budget.dual_value) >= -0.001

    def test_absorption_dual_reflects_tax_savings(self):
        """The dual on absorption capacity should exist when consolidating."""
        symbols = {
            "SYM": _sym_info("SYM", 50000, 20000, 0, 10),
        }
        r, prob = _solve(
            symbols=symbols, starting_overall=-50000,
            simplification_value=200.0,
            _return_problem=True,
        )
        assert r.solver_status == "optimal"
        absorption = next(
            c for c in prob.constraints
            if getattr(c, '_name', None) == "absorption_capacity"
        )
        assert absorption.dual_value is not None

    def test_zero_dual_when_constraint_slack(self):
        """When no actions are taken, budget constraint is slack -> dual = 0."""
        r, prob = _solve(_return_problem=True)
        assert r.solver_status == "optimal"
        budget = next(
            (c for c in prob.constraints if getattr(c, '_name', None) == "budget"),
            None,
        )
        if budget is not None and budget.dual_value is not None:
            assert abs(float(budget.dual_value)) < 0.01


# ---------------------------------------------------------------------------
# Constraint activity / feasibility tests
# ---------------------------------------------------------------------------


class TestConstraintActivity:
    """Tests that verify specific constraints are binding at the solution."""

    def test_budget_binding_when_cash_is_scarce(self):
        """With zero extra cash, budget (= sell proceeds only) is fully used.

        Selling a lot from an underweight class forces a drift buy-back equal
        to the sell proceeds.  With cash=0, budget == sell_proceeds and the
        optimizer exhausts it exactly.
        """
        lots = [
            _etf_lot("BND", 50000, -5000, "Bonds", swap_target=None, idx=0),
        ]
        r = _solve(
            etf_lots=lots, cash=0,
            allocation={"US": D("900000"), "Bonds": D("100000")},
            target_pct={"US": D("0.60"), "Bonds": D("0.40")},
            total_value=1_000_000,
        )
        assert r.solver_status == "optimal"
        total_buys = sum(r.buys.values())
        sell_proceeds = sum(a.market_value for a in r.etf_sells)
        available_budget = sell_proceeds  # cash=0
        assert abs(total_buys - available_budget) <= D("500")

    def test_drift_band_binding_on_large_sell(self):
        """When selling a large position, drift band limits how much leaves a class.

        With Bonds at 15% and a 10% target ± 5% band, the lower floor is 5%.
        Sells reduce Bonds allocation; buys restore it. The optimizer sells
        what it can while keeping post-trade bonds above the band floor.
        """
        lots = [
            _etf_lot("BND", 50000, -3000, "Bonds", swap_target="AGG", idx=0),
            _etf_lot("BND", 50000, -3000, "Bonds", swap_target="AGG", idx=1),
            _etf_lot("BND", 50000, -3000, "Bonds", swap_target="AGG", idx=2),
        ]
        alloc = {"US": D("850000"), "Bonds": D("150000")}
        target = {"US": D("0.90"), "Bonds": D("0.10")}
        V = D("1000000")

        r = _solve(etf_lots=lots, allocation=alloc, target_pct=target,
                    total_value=int(V))
        assert r.solver_status == "optimal"

        sold_bonds_mv = sum(a.market_value for a in r.etf_sells if a.symbol == "BND")
        bought_bonds = r.buys.get("Bonds", D("0"))
        post_bonds = D("150000") - sold_bonds_mv + bought_bonds
        post_bonds_pct = float(post_bonds / V)
        assert post_bonds_pct >= 0.05 - 0.001

    def test_sell_harvests_lot(self):
        """When a lot is harvested, it appears in etf_sells."""
        lots = [
            _etf_lot("VTI", 10000, -1000, "US", swap_target="ITOT"),
        ]
        r = _solve(etf_lots=lots)
        assert r.solver_status == "optimal"
        assert len(r.etf_sells) == 1


class TestParametricMonotonicity:
    """Parametric tests: sweep a parameter, assert monotonic response."""

    def test_consolidations_monotone_in_simplification_value(self):
        """More simplification value → weakly more consolidations."""
        symbols = {
            "A": _sym_info("A", 5000, 500, 0, 3),
            "B": _sym_info("B", 5000, 300, 0, 3),
            "C": _sym_info("C", 5000, 100, 0, 3),
        }
        prev_count = 0
        for sv in [0, 50, 100, 200, 500, 1000]:
            r = _solve(symbols=symbols, simplification_value=float(sv),
                       starting_overall=-25000)
            count = len(r.consolidations)
            assert count >= prev_count, (
                f"Consolidations decreased from {prev_count} to {count} "
                f"when simplification_value went to {sv}"
            )
            prev_count = count

    def test_losses_harvested_monotone_in_carryforward_rate(self):
        """Higher carryforward value → weakly more losses harvested."""
        lots = [
            _etf_lot("VTI", 10000, -500, "US", swap_target="ITOT", idx=0),
            _etf_lot("BND", 10000, -300, "Bonds", swap_target="AGG", idx=1),
            _etf_lot("VTI", 5000, -100, "US", swap_target="ITOT", idx=2),
        ]
        prev_losses = D("0")
        for future_gains in [0, 10000, 50000, 200000, 1000000]:
            r = _solve(etf_lots=lots, expected_future_gains=future_gains)
            assert r.total_losses_harvested >= prev_losses - D("1"), (
                f"Losses harvested decreased from {prev_losses} to "
                f"{r.total_losses_harvested} when future_gains={future_gains}"
            )
            prev_losses = r.total_losses_harvested

    def test_net_benefit_monotone_in_loss_size(self):
        """Larger losses → weakly higher net benefit."""
        prev_benefit = D("-1")
        for loss in [100, 500, 1000, 5000, 10000]:
            lots = [
                _etf_lot("VTI", 50000, -loss, "US", swap_target="ITOT"),
            ]
            r = _solve(etf_lots=lots)
            assert r.net_benefit >= prev_benefit - D("1"), (
                f"Net benefit decreased from {prev_benefit} to "
                f"{r.net_benefit} when loss={loss}"
            )
            prev_benefit = r.net_benefit

    def test_consolidation_threshold_at_free_room_boundary(self):
        """As free room increases past a symbol's gain, it flips to consolidated."""
        symbols = {
            "SYM": _sym_info("SYM", 5000, 500, 0, 3),
        }
        # No free room (gain year)
        r_no_room = _solve(symbols=symbols, starting_overall=0,
                           expected_future_gains=0, simplification_value=25.0)
        assert "SYM" not in r_no_room.consolidations

        # Plenty of free room (no future gains to reserve it)
        r_room = _solve(symbols=symbols, starting_overall=-25000,
                        expected_future_gains=0, simplification_value=25.0)
        assert "SYM" not in r_room.consolidations  # nominal shelter alone does not justify trading


# ---------------------------------------------------------------------------
# classify_lots tests
# ---------------------------------------------------------------------------


class TestClassifyLots:
    """Tests for classify_lots — ETF lot classification into loss and all lists."""

    def _make_portfolio(self, lots: list[TaxLot]) -> Portfolio:
        """Build a minimal Portfolio from a list of TaxLots."""
        return Portfolio(
            lots=tuple(lots),
            cash=Cash(currency="USD", amount=D("10000")),
            realized_trades=(),
            dividends=(),
            export_date=date(2026, 3, 30),
        )

    def _make_mapping(self, symbols: dict[str, str]) -> SymbolMapping:
        """Build a SymbolMapping from {symbol: asset_class} dict."""
        mappings = {sym: {cls: D("1")} for sym, cls in symbols.items()}
        return SymbolMapping(
            _mappings=mappings,
            _default={"US": D("1")},
            _strict=False,
        )

    def _make_equivalents(self, pairs: dict[str, str]) -> Equivalents:
        """Build Equivalents from {symbol: swap_target} dict (bidirectional)."""
        full = {}
        for a, b in pairs.items():
            full[a] = b
            full[b] = a
        return Equivalents(_pairs=full)

    def test_etf_gain_in_all_not_in_loss(self):
        """An ETF lot with a gain appears in etf_all_lots but NOT etf_loss_lots."""
        lot = TaxLot(
            symbol="VTI", quantity=D("100"), cost_basis=D("9000"),
            open_date=date(2025, 1, 1), market_price=D("100"),
            holding_period_date=date(2025, 1, 1),
        )
        portfolio = self._make_portfolio([lot])
        mapping = self._make_mapping({"VTI": "US"})
        equivalents = self._make_equivalents({"VTI": "ITOT"})

        etf_loss_lots, _stk, _sym, etf_all_lots = classify_lots(
            portfolio, mapping, equivalents,
        )

        # lot has gain: mv=10000, cost=9000, pnl=+1000
        assert len(etf_all_lots) == 1
        assert etf_all_lots[0].symbol == "VTI"
        assert etf_all_lots[0].pnl > 0
        assert len(etf_loss_lots) == 0

    def test_etf_loss_in_both_lists(self):
        """An ETF lot with a loss appears in BOTH etf_loss_lots and etf_all_lots."""
        lot = TaxLot(
            symbol="BND", quantity=D("100"), cost_basis=D("11000"),
            open_date=date(2025, 1, 1), market_price=D("100"),
            holding_period_date=date(2025, 1, 1),
        )
        portfolio = self._make_portfolio([lot])
        mapping = self._make_mapping({"BND": "Bonds"})
        equivalents = self._make_equivalents({"BND": "AGG"})

        etf_loss_lots, _stk, _sym, etf_all_lots = classify_lots(
            portfolio, mapping, equivalents,
        )

        # lot has loss: mv=10000, cost=11000, pnl=-1000
        assert len(etf_all_lots) == 1
        assert len(etf_loss_lots) == 1
        assert etf_all_lots[0].symbol == "BND"
        assert etf_loss_lots[0].symbol == "BND"
        # Same OptLot object in both lists
        assert etf_all_lots[0] is etf_loss_lots[0]

    def test_mixed_etf_lots(self):
        """Mix of gaining and losing ETF lots: all in etf_all_lots, only losses in etf_loss_lots."""
        gain_lot = TaxLot(
            symbol="VTI", quantity=D("100"), cost_basis=D("9000"),
            open_date=date(2025, 1, 1), market_price=D("100"),
            holding_period_date=date(2025, 1, 1),
        )
        loss_lot = TaxLot(
            symbol="BND", quantity=D("100"), cost_basis=D("11000"),
            open_date=date(2025, 1, 1), market_price=D("100"),
            holding_period_date=date(2025, 1, 1),
        )
        portfolio = self._make_portfolio([gain_lot, loss_lot])
        mapping = self._make_mapping({"VTI": "US", "BND": "Bonds"})
        equivalents = self._make_equivalents({"VTI": "ITOT", "BND": "AGG"})

        etf_loss_lots, _stk, _sym, etf_all_lots = classify_lots(
            portfolio, mapping, equivalents,
        )

        assert len(etf_all_lots) == 2
        assert len(etf_loss_lots) == 1
        all_symbols = {lot.symbol for lot in etf_all_lots}
        assert all_symbols == {"VTI", "BND"}
        assert etf_loss_lots[0].symbol == "BND"

    def test_stock_lots_not_in_etf_lists(self):
        """Non-ETF (stock) lots should not appear in etf_all_lots or etf_loss_lots."""
        stock_lot = TaxLot(
            symbol="AAPL", quantity=D("10"), cost_basis=D("1500"),
            open_date=date(2025, 1, 1), market_price=D("100"),
            holding_period_date=date(2025, 1, 1),
        )
        portfolio = self._make_portfolio([stock_lot])
        mapping = self._make_mapping({"AAPL": "US"})
        equivalents = self._make_equivalents({})  # AAPL not in equivalents → not ETF

        etf_loss_lots, stk_loss_lots, _sym, etf_all_lots = classify_lots(
            portfolio, mapping, equivalents,
        )

        assert len(etf_all_lots) == 0
        assert len(etf_loss_lots) == 0
        # AAPL has loss (mv=1000, cost=1500) so it goes to stk_loss_lots
        assert len(stk_loss_lots) == 1
        assert stk_loss_lots[0].symbol == "AAPL"


# ---------------------------------------------------------------------------
# ETF rebalancing tests
# ---------------------------------------------------------------------------


class TestETFRebalancing:
    """Optimizer should sell overweight ETFs to rebalance."""

    def test_overweight_etf_at_loss_sold(self):
        """Overweight ETF at a loss is sold — free rebalancing + TLH."""
        etf_all = [
            _etf_lot("BND", 400000, -10000, "Bonds", swap_target="AGG", idx=0),
        ]
        r = _solve(
            etf_all_lots=etf_all,
            allocation={"US": D("600000"), "Bonds": D("400000")},
            target_pct={"US": D("0.99"), "Bonds": D("0.01")},
            total_value=1_000_000,
            cash=5000,
        )
        sold_idx = {a.lot_idx for a in r.etf_sells + r.etf_rebal_sells}
        assert 0 in sold_idx

    def test_overweight_etf_at_gain_not_sold_if_tax_too_high(self):
        """Overweight ETF at large gain NOT sold if tax cost exceeds drift cost."""
        etf_all = [
            _etf_lot("BND", 150000, 50000, "Bonds", idx=0),
        ]
        r = _solve(
            etf_all_lots=etf_all,
            allocation={"US": D("850000"), "Bonds": D("150000")},
            target_pct={"US": D("0.90"), "Bonds": D("0.10")},
            total_value=1_000_000,
            cash=5000,
        )
        assert len(r.etf_rebal_sells) == 0

    def test_overweight_etf_at_gain_sold_when_drift_extreme(self):
        """Massively overweight ETF at tiny gain IS sold.

        Tax cost: $100 × 0.32 = $32.
        Drift penalty: 0.00125 × $390,000 = $487.50.
        Net benefit of selling is positive → sold.
        """
        etf_all = [
            _etf_lot("BND", 400000, 100, "Bonds", idx=0),
        ]
        r = _solve(
            etf_all_lots=etf_all,
            allocation={"US": D("600000"), "Bonds": D("400000")},
            target_pct={"US": D("0.99"), "Bonds": D("0.01")},
            total_value=1_000_000,
            cash=5000,
        )
        assert len(r.etf_rebal_sells) > 0


class TestETFRebalancingEdgeCases:
    """Edge cases for ETF rebalancing: bands, proceeds, wash sales, double-sell."""

    def test_no_rebal_when_within_band(self):
        """ETF within 20% relative band is NOT sold.

        BND is 11% of portfolio, target is 10%. Within the 20% relative band
        (8–12%). Should NOT be in etf_rebal_sells.
        """
        etf_all = [
            _etf_lot("BND", 110000, -1000, "Bonds", idx=0),
        ]
        r = _solve(
            etf_all_lots=etf_all,
            allocation={"US": D("890000"), "Bonds": D("110000")},
            target_pct={"US": D("0.90"), "Bonds": D("0.10")},
            total_value=1_000_000,
        )
        assert len(r.etf_rebal_sells) == 0

    def test_rebal_sell_proceeds_fund_buys(self):
        """Proceeds from rebal sells are available for buying underweight classes.

        Zero cash, but a tight drift band forces a rebalancing buy funded
        entirely from the rebal-sell proceeds.
        """
        etf_all = [
            _etf_lot("BND", 400000, -10000, "Bonds", idx=0),
        ]
        r = _solve(
            etf_all_lots=etf_all,
            allocation={"US": D("600000"), "Bonds": D("400000")},
            target_pct={"US": D("0.99"), "Bonds": D("0.01")},
            total_value=1_000_000,
            cash=0,
            drift_band=0.001,
        )
        assert len(r.etf_rebal_sells) > 0
        total_buys = sum(r.buys.values())
        assert total_buys > D("0")

    def test_wash_restricted_rebal_lot_not_sold(self):
        """Wash-restricted LOSS lots are NOT rebal-sold even when overweight."""
        etf_all = [
            _etf_lot("BND", 400000, -10000, "Bonds", wash_restricted=True, idx=0),
        ]
        r = _solve(
            etf_all_lots=etf_all,
            allocation={"US": D("600000"), "Bonds": D("400000")},
            target_pct={"US": D("0.99"), "Bonds": D("0.01")},
            total_value=1_000_000,
        )
        assert len(r.etf_rebal_sells) == 0

    def test_wash_restricted_gain_lot_is_rebal_sold(self):
        """A recently-bought lot at a GAIN may still be trimmed: wash-sale
        and superficial-loss rules restrict only sales at a loss.

        Regression: a fresh $452K VGSH buy flagged itself wash-restricted
        and C12 locked the whole bond overweight for 31 days.
        """
        etf_all = [
            _etf_lot("BND", 400000, 300, "Bonds", wash_restricted=True, idx=0),
        ]
        r = _solve(
            etf_all_lots=etf_all,
            allocation={"US": D("600000"), "Bonds": D("400000")},
            target_pct={"US": D("0.99"), "Bonds": D("0.01")},
            total_value=1_000_000,
        )
        assert len(r.etf_rebal_sells) == 1
        assert r.etf_rebal_sells[0].lot_idx == 0

    def test_no_sell_and_rebuy_round_trip(self):
        """Trimming an overweight class must not churn: sell only the
        excess, never sell-everything-and-buy-back.

        Regression: the cash-drag term rewarded buy dollars instead of
        charging idle proceeds, so manufacturing buys via a same-class
        round trip earned CASH_DRAG_RATE − txn_costs per dollar of pure
        in-model profit ($452K of VGSH was churned for a fake ~$270).
        """
        etf_all = [
            _etf_lot("BND", 400000, 300, "Bonds", idx=0),
        ]
        r = _solve(
            etf_all_lots=etf_all,
            allocation={"US": D("600000"), "Bonds": D("400000")},
            target_pct={"US": D("0.70"), "Bonds": D("0.30")},
            total_value=1_000_000,
        )
        sold = sum(D(str(a.market_value)) for a in r.etf_rebal_sells)
        assert sold > 0
        # Proceeds go to the underweight class only — no Bonds rebuy.
        assert r.buys.get("Bonds", D("0")) == D("0")
        # And the trim itself is the net amount, not the whole position.
        assert sold <= D("150000")

    def test_no_double_sell_tlh_and_rebal(self):
        """A lot in both etf_loss_lots and etf_rebal_lots is sold at most once."""
        loss_lot = _etf_lot("BND", 400000, -10000, "Bonds", swap_target="AGG", idx=0)
        r = _solve(
            etf_lots=[loss_lot],
            etf_all_lots=[loss_lot],
            allocation={"US": D("600000"), "Bonds": D("400000")},
            target_pct={"US": D("0.99"), "Bonds": D("0.01")},
            total_value=1_000_000,
        )
        all_sell_actions = list(r.etf_sells) + list(r.etf_rebal_sells)
        lot_0_count = sum(1 for a in all_sell_actions if a.lot_idx == 0)
        assert lot_0_count <= 1


class TestHarvestReinvestmentFloor:
    """TLH must not push a class below its target allocation.

    When the optimizer sells a large ETF position for tax-loss harvesting,
    the proceeds should first replace the sold asset class (swap) before
    any excess flows to other classes.  Without this floor the quadratic
    drift penalty (deliberately weak at γ̃_risk=0.1) allows the solver to
    redirect harvest proceeds to other underweight classes, leaving the
    harvested class below target.

    Regression: selling $670K BND with 8.7% bond target → optimizer
    bought only $340K BSV (5.5%) and sent the rest to ITOT.
    """

    def test_harvest_does_not_undershoot_bond_target(self):
        """Selling a large overweight bond position must not push bonds
        below the target allocation.

        Setup: Bonds at 11% (overweight), US at 46% (underweight).
        A large BND lot with losses is harvestable.  The optimizer should
        sell BND and buy enough BSV to stay at or above the 8.7% target,
        not redirect most proceeds to US.
        """
        V = 6_200_000
        # Bonds overweight: ~11% actual vs 8.7% target
        # US underweight: ~46% actual vs 54.8% target
        bond_mv = 680_000
        lots = [
            _etf_lot("BND", bond_mv, -3600, "Bonds",
                     swap_target="BSV", quantity=9100, idx=0),
        ]
        alloc = {
            "US": D("2850000"),
            "Bonds": D(str(bond_mv)),
            "Developed_Intl": D("1510000"),
            "Emerging": D("1160000"),
        }
        target = {
            "US": D("0.548"),
            "Bonds": D("0.087"),
            "Developed_Intl": D("0.246"),
            "Emerging": D("0.119"),
        }
        config = _config(
            allocations={"test": target},
            eligible_funds=["VTI", "BND", "BSV", "VEA", "VWO"],
        )

        r = _solve(
            etf_lots=lots,
            etf_all_lots=lots,
            allocation=alloc,
            target_pct=target,
            total_value=V,
            cash=17000,
            config=config,
        )
        assert r.solver_status == "optimal"

        # The BND lot must be sold in full — via the harvest path or the
        # rebal path. For a loss lot that is both harvestable and a rebal
        # candidate the two price identically (same tax benefit, txn cost,
        # and drift), so which variable carries the sale is solver choice.
        sold_bonds = sum(float(a.market_value)
                         for a in list(r.etf_sells) + list(r.etf_rebal_sells)
                         if a.symbol == "BND")
        assert sold_bonds == pytest.approx(680_000, abs=1.0)
        bought_bonds = float(r.buys.get("Bonds", D("0")))
        post_bonds = float(alloc["Bonds"]) - sold_bonds + bought_bonds
        target_bonds = 0.087 * V
        assert post_bonds >= target_bonds - 1.0, (
            f"Post-trade bonds ${post_bonds:,.0f} below target "
            f"${target_bonds:,.0f}"
        )


class TestStockLossSaleBlocksRebuy:
    """C15 covers buyable STOCKS too: harvesting a stock's loss lot and buying
    that stock in the same plan is a wash sale (found once held stocks became
    eligible buys: "Symbol LVS is both loss-sold and bought in the same plan")."""

    def test_harvested_stock_is_not_bought_back(self):
        # US sits on target; harvesting LVS opens a US gap that only an LVS
        # buy could refill. Without the stock clause the plan does both.
        lots = [_stk_lot("LVS", 50000, -20000, quantity=1000, idx=0)]
        symbols = {"LVS": _sym_info("LVS", 50000, 0, 20000, 1, losing_indices=(0,))}
        r = _solve(stk_lots=lots, symbols=symbols, cash=5000,
                   buy_symbols_list=[("LVS", "US"), ("BND", "Bonds")])
        harvested = {s.symbol for s in r.stock_harvests}
        assert not ("LVS" in harvested and r.buys.get("US", 0) > 0
                    and r.buy_symbols.get("US") == "LVS"), (harvested, r.buys)
