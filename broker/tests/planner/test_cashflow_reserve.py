"""Tests for cash-flow-aware bond reserve computation.

TDD: tests written before implementation.

Three layers:
  1. Property-based (hypothesis) — random cash flow schedules, verify invariants
  2. Scenario unit tests — independently invented schedules
  3. Integration — orchestrator suppresses bond rebal when reserve covers overweight
"""

from datetime import date, timedelta
from decimal import Decimal

import pytest
from hypothesis import given, assume, settings
from hypothesis import strategies as st

from src.planner.config import FutureCashNeed
from src.planner.optimizer.cashflow_reserve import compute_cashflow_bond_reserve


# ---------------------------------------------------------------------------
# Helpers for building test cash flows
# ---------------------------------------------------------------------------

def _flow(name: str, amount: float, d: date) -> FutureCashNeed:
    return FutureCashNeed(name=name, amount=Decimal(str(amount)), target_date=d)


TODAY = date(2026, 1, 10)


# ---------------------------------------------------------------------------
# Layer 1: Property-based tests
# ---------------------------------------------------------------------------

# Strategy: generate a list of (days_from_today, amount) pairs
_cash_flow_entry = st.tuples(
    st.integers(min_value=0, max_value=730),   # days from today
    st.decimals(min_value=1, max_value=1_000_000, places=2, allow_nan=False, allow_infinity=False),
)


class TestProperties:
    """Invariants that must hold for ALL cash flow configurations."""

    @given(
        outflows=st.lists(_cash_flow_entry, min_size=0, max_size=10),
        inflows=st.lists(_cash_flow_entry, min_size=0, max_size=10),
        horizon=st.integers(min_value=1, max_value=36),
    )
    @settings(max_examples=500)
    def test_reserve_is_non_negative(self, outflows, inflows, horizon):
        """Reserve can never be negative — you never need negative bonds."""
        outs = tuple(
            _flow(f"out{i}", float(amt), TODAY + timedelta(days=d))
            for i, (d, amt) in enumerate(outflows)
        )
        ins = tuple(
            _flow(f"in{i}", float(amt), TODAY + timedelta(days=d))
            for i, (d, amt) in enumerate(inflows)
        )
        reserve = compute_cashflow_bond_reserve(
            outflows=outs, inflows=ins, as_of=TODAY, horizon_months=horizon,
        )
        assert reserve >= 0

    @given(
        outflows=st.lists(_cash_flow_entry, min_size=0, max_size=10),
        inflows=st.lists(_cash_flow_entry, min_size=0, max_size=10),
        horizon=st.integers(min_value=1, max_value=36),
    )
    @settings(max_examples=500)
    def test_reserve_at_most_total_outflows(self, outflows, inflows, horizon):
        """Reserve can't exceed total outflows — you never hold more bonds
        than the total cash you'll need to spend."""
        outs = tuple(
            _flow(f"out{i}", float(amt), TODAY + timedelta(days=d))
            for i, (d, amt) in enumerate(outflows)
        )
        ins = tuple(
            _flow(f"in{i}", float(amt), TODAY + timedelta(days=d))
            for i, (d, amt) in enumerate(inflows)
        )
        reserve = compute_cashflow_bond_reserve(
            outflows=outs, inflows=ins, as_of=TODAY, horizon_months=horizon,
        )
        # Only count outflows within the horizon
        cutoff = TODAY + timedelta(days=horizon * 30)
        total_outs = sum(
            (o.amount for o in outs if o.target_date <= cutoff), Decimal("0")
        )
        assert reserve <= total_outs

    @given(
        inflows=st.lists(_cash_flow_entry, min_size=0, max_size=10),
        horizon=st.integers(min_value=1, max_value=36),
    )
    @settings(max_examples=200)
    def test_no_outflows_means_zero_reserve(self, inflows, horizon):
        """With no outflows, reserve is always zero regardless of inflows."""
        ins = tuple(
            _flow(f"in{i}", float(amt), TODAY + timedelta(days=d))
            for i, (d, amt) in enumerate(inflows)
        )
        reserve = compute_cashflow_bond_reserve(
            outflows=(), inflows=ins, as_of=TODAY, horizon_months=horizon,
        )
        assert reserve == 0

    @given(
        outflows=st.lists(_cash_flow_entry, min_size=1, max_size=10),
        horizon=st.integers(min_value=1, max_value=36),
    )
    @settings(max_examples=200)
    def test_no_inflows_reserve_equals_max_cumulative_outflow(self, outflows, horizon):
        """With no inflows, reserve equals the max cumulative outflow
        within the horizon — the worst point in the walk."""
        outs = tuple(
            _flow(f"out{i}", float(amt), TODAY + timedelta(days=d))
            for i, (d, amt) in enumerate(outflows)
        )
        reserve = compute_cashflow_bond_reserve(
            outflows=outs, inflows=(), as_of=TODAY, horizon_months=horizon,
        )
        # Manually compute: sum all outflows within horizon, sorted by date
        cutoff = TODAY + timedelta(days=horizon * 30)
        in_horizon = sorted(
            [o for o in outs if o.target_date <= cutoff],
            key=lambda o: o.target_date,
        )
        cumulative = Decimal("0")
        max_cumulative = Decimal("0")
        for o in in_horizon:
            cumulative += o.amount
            max_cumulative = max(max_cumulative, cumulative)
        assert reserve == max_cumulative

    @given(
        outflows=st.lists(_cash_flow_entry, min_size=0, max_size=10),
        inflows=st.lists(_cash_flow_entry, min_size=0, max_size=10),
    )
    @settings(max_examples=200)
    def test_all_flows_outside_horizon_means_zero(self, outflows, inflows):
        """Flows beyond the horizon don't affect the reserve."""
        # Place all flows at day 400+, use horizon of 12 months (~365 days)
        outs = tuple(
            _flow(f"out{i}", float(amt), TODAY + timedelta(days=d + 400))
            for i, (d, amt) in enumerate(outflows)
        )
        ins = tuple(
            _flow(f"in{i}", float(amt), TODAY + timedelta(days=d + 400))
            for i, (d, amt) in enumerate(inflows)
        )
        reserve = compute_cashflow_bond_reserve(
            outflows=outs, inflows=ins, as_of=TODAY, horizon_months=12,
        )
        assert reserve == 0


# ---------------------------------------------------------------------------
# Layer 2: Scenario unit tests
# ---------------------------------------------------------------------------

class TestScenarios:
    """Independent amounts and offsets; no household cash-flow history."""

    @pytest.mark.parametrize("inflows,outflows,expected", [
        ([(10, 800)], [(20, 300)], 0),
        ([(20, 800)], [(10, 300)], 300),
        ([(10, 100), (20, 100), (30, 100), (80, 900)], [(40, 800)], 500),
        ([], [(10, 300), (20, 800)], 1100),
        ([(10, 800)], [(10, 300)], 0),
        ([], [], 0),
        ([], [(550, 800)], 0),
        ([(-10, 900), (10, 100), (20, 100), (30, 800)], [(40, 500)], 0),
        ([(-10, 900), (10, 100), (20, 100), (550, 800)], [(40, 500)], 300),
    ], ids=["inflow-first", "outflow-first", "partial-offset", "multiple-outflows",
            "same-date", "empty", "outside-horizon", "past-inflow-excluded",
            "delayed-inflow-outside-horizon"])
    def test_reserve(self, inflows, outflows, expected):
        def flows(rows):
            return tuple(_flow("Invented", amount, TODAY + timedelta(days=days))
                         for days, amount in rows)
        assert compute_cashflow_bond_reserve(
            outflows=flows(outflows), inflows=flows(inflows),
            as_of=TODAY, horizon_months=12,
        ) == Decimal(expected)
