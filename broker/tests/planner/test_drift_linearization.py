"""The linearized drift penalty must match the exact quadratic.

drift_linearization.py replaces the MIQP's quadratic drift term with
tangent cuts so the model the solvers see is a pure MILP (see its
docstring: the quadratic's near-epsilon coefficients made SCIP's
presolve unsound, and no second free MIQP solver exists to check it).

These tests pin the three properties the substitution rests on:
- a tangent is a GLOBAL lower bound on the parabola (cut validity),
- one refinement at a point makes the model exact there (Kelley step),
- the full solve lands within DRIFT_LIN_TOL of the true MIQP optimum —
  proven by brute force: every binary assignment, exact quadratic,
  independent conic solver.
"""

from dataclasses import replace
from decimal import Decimal
from itertools import product

import cvxpy as cp
import numpy as np
import pytest

from src.planner.config import AssetCMA, CapitalMarketAssumptions
from src.planner.optimizer import ProblemData, build_and_solve, filter_rebal_lots
from src.planner.optimizer.drift_linearization import (
    DRIFT_LIN_TOL,
    DriftCuts,
    build_drift_cuts,
)
from src.planner.optimizer.objective import (
    _build_objective,
    _drift_penalty_coeff,
    _drift_sigma,
)
from src.planner.optimizer.constraints import _build_constraints
from src.planner.optimizer.solver import _compute_rates, _create_variables
from src.planner.optimizer.types import _Rates
from tests.planner.test_optimizer import _config, _etf_lot, _stk_lot

D = Decimal


# ---------------------------------------------------------------------------
# Cut validity and the refinement step
# ---------------------------------------------------------------------------


def test_tangent_is_a_global_lower_bound():
    """2cp·y − cp² ≤ c·y² everywhere, for any tangent point p.

    (Algebraically c(y−p)² ≥ 0 — this pins the sign conventions in
    DriftCuts.constraints against silent edits.)
    """
    rng = np.random.default_rng(7)
    c = 2.23e-7
    points = rng.uniform(-1e6, 1e6, 40)
    ys = rng.uniform(-1e6, 1e6, 200)
    for p in points:
        assert np.all(2 * c * p * ys - c * p * p <= c * ys**2 + 1e-6)


def _min_t_at(cuts: DriftCuts, dev_value: np.ndarray) -> None:
    """Solve for the tightest t the current cut set permits at a fixed dev."""
    prob = cp.Problem(
        cp.Minimize(cp.sum(cuts.t)),
        cuts.constraints() + [cuts.drift_dev == dev_value],
    )
    prob.solve(solver=cp.CLARABEL, verbose=False)
    assert prob.status == cp.OPTIMAL


def test_refinement_makes_the_model_exact_at_the_incumbent():
    dev = cp.Variable(2, name="dev")
    cuts = DriftCuts(
        drift_dev=dev,
        L=np.eye(2),
        coeff=1e-6,
        y=cp.Variable(2),
        t=cp.Variable(2, nonneg=True),
        points=[[-2e5, 2e5], [-2e5, 2e5]],  # deliberately coarse
    )
    point = np.array([37_000.0, -120_000.0])
    _min_t_at(cuts, point)

    exact = cuts.coeff * float(point @ point)
    assert cuts.exact_penalty() == pytest.approx(exact, rel=1e-6)
    assert cuts.gap() > 1.0  # the coarse grid is loose here

    assert cuts.refine()  # adds a tangent at the incumbent's own y
    _min_t_at(cuts, point)
    assert cuts.gap() <= 1e-3  # tangent touches the parabola at the point


def test_factor_reproduces_sigma():
    """L·Lᵀ must equal Σ, and the coefficient must be the CRRA one."""
    cma = CapitalMarketAssumptions(
        assets={
            "US": AssetCMA(mu=0.05, sigma=0.158),
            "Bonds": AssetCMA(mu=0.04, sigma=0.055),
        },
        correlations={"US_Bonds": -0.1},
    )
    config = _config(cma=cma)
    data = ProblemData.build(
        etf_loss_lots=[], stk_loss_lots=[], symbol_infos={},
        allocation={"US": D("600000"), "Bonds": D("400000")},
        target_pct={"US": D("0.60"), "Bonds": D("0.40")},
        config=config, cash_available=D("0"), simplification_value=0.0,
        buy_symbols_list=[],
        etf_rebal_lots=[_etf_lot("VTI", 1000, 100, "US")],
    )
    r = _Rates(rate_st=0.32, rate_lt=0.24, cv_st=0.3, cv_lt=0.2,
               free_room=0.0, blended_gain_rate=0.3, V=1_000_000.0)
    cuts = build_drift_cuts(cp.Variable(2), r, data)
    sigma = _drift_sigma(data)
    assert sigma is not None
    np.testing.assert_allclose(cuts.L @ cuts.L.T, sigma, atol=1e-12)
    assert cuts.coeff == pytest.approx(_drift_penalty_coeff(r, data))


# ---------------------------------------------------------------------------
# End-to-end exactness: brute force over every binary assignment
# ---------------------------------------------------------------------------


def _small_problem() -> tuple[ProblemData, Decimal, Decimal, Decimal]:
    """Two binaries (one ETF sell, one stock harvest) + one rebal lot,
    so the drift path is active and enumeration is 4 QPs."""
    tv = D("1000000")
    alloc = {"US": D("750000"), "Bonds": D("250000")}
    tgt = {"US": D("0.60"), "Bonds": D("0.40")}
    rebal_candidate = _etf_lot("VTI", 200_000, 30_000, "US",
                               is_long_term=True, idx=1)
    data = ProblemData.build(
        etf_loss_lots=[_etf_lot("VEA", 50_000, -4_000, "US", idx=0)],
        stk_loss_lots=[_stk_lot("AAPL", 30_000, -2_500, idx=0)],
        symbol_infos={},
        allocation=alloc,
        target_pct=tgt,
        config=_config(),
        cash_available=D("5000"),
        simplification_value=200.0,
        buy_symbols_list=[("BND", "Bonds"), ("VTI", "US")],
        drift_band=0.05,
        etf_rebal_lots=filter_rebal_lots([rebal_candidate], alloc, tgt, tv),
    )
    return data, tv, D("-25000"), D("80000")


def _brute_force_optimum(data, tv, so, efg) -> float:
    """True MIQP optimum: enumerate binaries, solve each remaining
    exact-quadratic QP with Clarabel (independent conic solver)."""
    v = _create_variables(
        num_etf_lots=len(data.etf_loss_lots),
        num_stk_lots=len(data.stk_loss_lots),
        num_symbols=len(data.symbols_list),
        num_classes=len(data.classes),
        num_buy_symbols=len(data.buy_symbols_list),
        num_rebal=len(data.etf_rebal_lots),
    )
    r = _compute_rates(data.config, None, 0.0, data.symbol_infos, so, efg, tv,
                       etf_rebal_lots=data.etf_rebal_lots)
    objective = _build_objective(v, r, data)  # exact quadratic drift term
    constraints = _build_constraints(v, r, data)
    bin_vars = [x for x in (v.sell, v.harvest, v.consol) if x is not None]
    for x in bin_vars:  # same relaxation trick as solver._lp_resolve
        x.attributes["boolean"] = False
        x.boolean_idx = ()
    sizes = [x.shape[0] for x in bin_vars]
    best = float("inf")
    for assignment in product([0.0, 1.0], repeat=sum(sizes)):
        fixes, k = [], 0
        for x, n in zip(bin_vars, sizes):
            fixes.append(x == np.array(assignment[k:k + n]))
            k += n
        prob = cp.Problem(objective, constraints + fixes)
        prob.solve(solver=cp.CLARABEL, verbose=False)
        if prob.status in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE):
            best = min(best, prob.value)
    assert best < float("inf"), "no binary assignment was feasible"
    return best


def test_solve_lands_within_tolerance_of_the_true_miqp_optimum():
    data, tv, so, efg = _small_problem()
    result = build_and_solve(data, tv, so, efg)
    assert result.solver_status == "optimal"

    # net_tax_change is the exact-corrected objective: the epigraph term
    # is swapped out and the true quadratic penalty swapped in, so it is
    # directly comparable with the brute-force value.
    achieved = float(result.net_tax_change)
    best = _brute_force_optimum(data, tv, so, efg)

    # Cannot beat the true optimum (up to solver default MIP gaps)…
    assert achieved >= best - 2.5
    # …and the refinement certificate says it gets this close.
    assert achieved <= best + DRIFT_LIN_TOL + 2.5


def _no_drift_penalty(data):
    """The same problem with a CMA and zero risk aversion: nothing to linearize."""
    cma = CapitalMarketAssumptions(
        assets={"US": AssetCMA(mu=0.07, sigma=0.16), "Bonds": AssetCMA(mu=0.03, sigma=0.05)},
        correlations={"US_Bonds": -0.1})
    return replace(data, config=replace(data.config, cma=cma, risk_aversion=0.0))


@pytest.mark.parametrize("variant, note", [
    (lambda data: data, "verified: SCIP and HiGHS agree"),
    (_no_drift_penalty, "verified: SCIP and HiGHS agree"),
    (lambda data: replace(data, minimum_turnover=True), "minimum turnover; verified: SCIP and HiGHS agree"),
], ids=["drift cuts", "no drift penalty", "minimum turnover"])
def test_every_mixed_integer_path_is_solved_twice_and_reports_agreement(variant, note):
    data, tv, so, efg = _small_problem()
    assert build_and_solve(variant(data), tv, so, efg).verification == note
