"""Integration test: optimizer postconditions on real portfolio data.

Runs the full optimizer pipeline (config → load → classify → solve)
against the actual portfolio and verifies structural postconditions.
Does NOT pin specific values — survives config and price changes.

Marked 'integration' — excluded from default pytest runs.
Run explicitly with IBKR_PRIVATE_VALIDATION=1 and configured runtime paths.
Uses report marks without a quote refresh; it does not establish current
trade-execution eligibility. Missing requested inputs fail validation.

Catches wiring bugs: reordered guards, wrong lot list passed to solver,
drawdown/cashflow reserve interactions that corrupt the rebal list.
"""

from decimal import Decimal
from pathlib import Path
from unittest.mock import patch

import pytest

from src.planner.allocation import compute_allocation_view
from src.planner.loader import load_portfolio
from src.planner.optimizer import OptimizerInputs
from src.planner.optimizer.orchestrator import compute_optimal_actions
from src.planner.wash import build_recent_buys, is_wash_restricted


@pytest.mark.integration
class TestOptimizerPostconditions:
    """Postconditions that must hold when the optimizer runs on real data."""

    @pytest.fixture(autouse=True, scope="class")
    def _run_optimizer(self, request, live_bundle):
        """Run the optimizer once for the whole class, cache the result.

        Mocks fetch_vt_drawdown to avoid network dependency — we're testing
        optimizer logic, not yfinance availability.
        """
        from src.planner.optimizer.market_state import MarketDrawdown

        mock_drawdown = MarketDrawdown(
            current_price=120.0, peak_price=120.0,
            drawdown_pct=0.0, suppress_rebal=False,
        )

        bundle = live_bundle
        portfolio = load_portfolio(
            Path(bundle.config.data_paths["positions"]),
            Path(bundle.config.data_paths["realized"]),
        )

        config = bundle.config
        mapping = bundle.mapping
        equivalents = bundle.equivalents
        target = config.allocations[config.default_allocation]

        with patch(
            "src.planner.optimizer.orchestrator.fetch_vt_drawdown",
            return_value=mock_drawdown,
        ):
            result = compute_optimal_actions(OptimizerInputs(
                portfolio=portfolio,
                mapping=mapping,
                equivalents=equivalents,
                config=config,
                target_allocation=target,
            ))

        request.cls.result = result
        request.cls.portfolio = portfolio
        request.cls.config = config
        request.cls.mapping = mapping
        request.cls.equivalents = equivalents
        request.cls.target = target

    def test_solver_optimal(self):
        """Solver found a solution."""
        assert self.result.solver_status == "optimal"

    def test_loss_sells_have_losses(self):
        """Every loss-harvest sell has negative PnL."""
        for action in self.result.sells:
            if action.action in ("sell", "harvest"):
                assert action.pnl < 0, (
                    f"Sell {action.symbol} has positive PnL {action.pnl}"
                )

    def test_harvest_losses_exceed_gains(self):
        """Harvested losses should exceed realized gains — we're a
        loss-harvesting optimizer, not a gain-taking one."""
        assert self.result.total_losses_harvested >= self.result.total_gains_realized, (
            f"Gains {self.result.total_gains_realized} exceed losses "
            f"{self.result.total_losses_harvested}"
        )

    def test_rebal_sells_in_overweight_classes(self):
        """Every rebalancing sell is in an overweight asset class."""
        alloc_view = compute_allocation_view(
            self.portfolio, self.mapping, self.target,
        )
        for action in self.result.sells:
            if action.action != "rebal_sell":
                continue
            cls = action.asset_class
            row = alloc_view[cls]
            assert row.actual_pct > row.target_pct, (
                f"Rebal sell in {cls} but actual {row.actual_pct:.4f} "
                f"<= target {row.target_pct:.4f}"
            )

    def test_no_wash_restricted_in_buy_symbols(self):
        """Buy symbols are wash-safe."""
        recent_buys = build_recent_buys(self.portfolio.lots)
        for buy in self.result.buys:
            restricted = is_wash_restricted(
                buy.symbol, self.equivalents, recent_buys,
            )
            assert not restricted, (
                f"Buy symbol {buy.symbol} for {buy.asset_class} is wash-restricted"
            )

    def test_buy_classes_are_underweight(self):
        """Cash buys go to underweight classes only."""
        alloc_view = compute_allocation_view(
            self.portfolio, self.mapping, self.target,
        )
        for buy in self.result.buys:
            if buy.dollars > 0:
                row = alloc_view[buy.asset_class]
                assert row.actual_pct < row.target_pct, (
                    f"Buy in {buy.asset_class} but actual {row.actual_pct:.4f} "
                    f">= target {row.target_pct:.4f}"
                )

    def test_no_bond_rebal_when_wash_restricted(self):
        """If BND is wash-restricted, no bond lots in rebal sells."""
        recent_buys = build_recent_buys(self.portfolio.lots)
        bnd_restricted = is_wash_restricted(
            "BND", self.equivalents, recent_buys,
        )
        if bnd_restricted:
            bond_rebal = [a for a in self.result.sells
                          if a.action == "rebal_sell" and a.asset_class == "Bonds"]
            assert len(bond_rebal) == 0, (
                f"BND is wash-restricted but {len(bond_rebal)} bond "
                f"rebal sells proposed"
            )

    def test_transaction_cost_non_negative(self):
        """Transaction cost is never negative."""
        assert self.result.transaction_cost >= 0
