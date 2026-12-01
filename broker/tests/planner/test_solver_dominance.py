"""The solver must not return a plan that a restriction of itself beats.

The dominance check is the cheap general form: restricting the feasible
set can never improve the objective. It needs no knowledge of what the
right answer is.

Root cause, found later: the quadratic drift penalty's coefficients sat
at SCIP's numerics/epsilon. drift_linearization.py removed the
quadratic entirely (tangent cuts → pure MILP), which closed the
residual gap this file used to tolerate at 5% and let every solve be
cross-checked against HiGHS.
"""

from decimal import Decimal

import pytest

import src.planner.optimizer.solver as solver_mod
from src.planner.optimizer.solver import SCIP_PARAMS, VERIFY_TOL


class TestSolverGuards:
    """The guards against a silently wrong solver are pinned here.

    The dual-reduction switches that used to live in SCIP_PARAMS were
    removed when drift_linearization.py fixed the formulation (default
    presolve and switches-off then produced identical plans). What
    protects correctness now is the runtime cross-check: every MILP
    solve is re-solved with HiGHS and disagreements are surfaced.
    """

    def test_time_limit_is_set(self):
        assert SCIP_PARAMS["limits/time"] > 0

    def test_disagreement_threshold_is_dollars_not_noise(self):
        """Above solver default MIP-gap noise, below any real plan delta."""
        assert 0 < VERIFY_TOL <= 10


@pytest.mark.integration
def test_unconstrained_plan_is_not_dominated_by_a_restriction(live_bundle):
    """Blocking the rebalance path must never produce a BETTER plan.

    Requires IBKR_PRIVATE_VALIDATION=1 and explicit runtime paths. Uses the
    selected report's marks without refreshing quotes. This is a structural
    optimizer check, not current trade-execution eligibility.
    """
    from pathlib import Path

    from src.planner.consolidation import compute_ytd_tax_position
    from src.planner.loader import load_portfolio
    from src.planner.optimizer import OptimizerInputs, compute_optimal_actions
    from src.planner.tax_engine import TaxEngine

    bundle = live_bundle
    cfg = bundle.config
    positions = Path(cfg.data_paths["positions"])
    realized = Path(cfg.data_paths["realized"])

    portfolio = load_portfolio(positions, realized)
    ytd = compute_ytd_tax_position(portfolio.realized_trades)
    engine = TaxEngine(bundle.tax_profile)

    def solve(block_rebal: bool) -> Decimal:
        original = solver_mod._build_constraints
        if block_rebal:
            def restricted(v, r, d):
                cs = original(v, r, d)
                return cs + [v.rebal == 0] if v.rebal is not None else cs
            solver_mod._build_constraints = restricted
        try:
            plan = compute_optimal_actions(OptimizerInputs(
                portfolio=portfolio, mapping=bundle.mapping,
                equivalents=bundle.equivalents, config=cfg,
                target_allocation=cfg.allocations[cfg.default_allocation],
                simplification_value=25.0, ytd=ytd, tax_engine=engine,
            ))
        finally:
            solver_mod._build_constraints = original
        return Decimal(str(plan.net_benefit))

    unconstrained = solve(block_rebal=False)
    restricted_value = solve(block_rebal=True)

    # Tolerance history: with the quadratic drift penalty this tolerated
    # a residual gap because no solver could
    # certify the MIQP. The linearized MILP is certified two ways —
    # tangent-gap ≤ DRIFT_LIN_TOL ($1) per solve, SCIP/HiGHS agreement
    # within VERIFY_TOL ($2.50) — so the two solves here can differ by
    # small-dollar amounts only: certificates plus default MIP gaps.
    tolerance = Decimal("5")
    assert unconstrained >= restricted_value - tolerance, (
        f"solver returned a materially dominated plan: unconstrained "
        f"scored {unconstrained:,.0f} but restricting the feasible set "
        f"scored {restricted_value:,.0f} — a "
        f"{(restricted_value - unconstrained) / restricted_value:.1%} gap. "
        f"An optimum cannot be beaten by a restriction of itself."
    )
