"""The linearized drift penalty must match the exact quadratic.

drift_linearization.py replaces the MIQP's quadratic drift term with
tangent cuts so the model the solvers see is a pure MILP (see its
docstring: the quadratic's near-epsilon coefficients made SCIP's
presolve unsound, and no second free MIQP solver exists to check it).

These tests pin the three properties the substitution rests on:
- a tangent is a GLOBAL lower bound on the parabola (cut validity),
- one refinement at a point makes the model exact there (Kelley step),
- the initial grid is fine enough that a plan inside the expected range
  needs no refinement, each one being a whole MILP solve,
- the full solve lands within DRIFT_LIN_TOL of the true MIQP optimum —
  proven by brute force: every binary assignment, exact quadratic,
  independent conic solver.
"""

import re
from dataclasses import replace
from decimal import Decimal
from itertools import product

import cvxpy as cp
import numpy as np
import pytest

import src.planner.optimizer.solver as solver_mod
from src.planner.config import AssetCMA, CapitalMarketAssumptions
from src.planner.optimizer import ProblemData, build_and_solve, filter_rebal_lots
from src.planner.optimizer.drift_linearization import (
    _MAX_GRID_INTERVALS,
    _MIN_GRID_INTERVALS,
    _SEED_SHARE,
    DRIFT_LIN_TOL,
    DriftCuts,
    _initial_grid,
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


def _two_asset_book() -> tuple[ProblemData, _Rates]:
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
    return data, r


def test_initial_grid_leaves_less_than_its_share_of_the_tolerance():
    """A plan anywhere in the expected range is under-stated by no more than the seed share.

    Between tangents `s` apart the model is short by at most c·(s/2)².
    The spacing keeps the factors' sum inside the seed share, checked
    here on the spacing itself and then by solving for the tightest t
    at plans drawn from the range.
    """
    data, r = _two_asset_book()
    cuts = build_drift_cuts(cp.Variable(2), r, data)
    budget = _SEED_SHARE * DRIFT_LIN_TOL

    worst = 0.0
    for pts in cuts.points:
        assert _MIN_GRID_INTERVALS < len(pts) < _MAX_GRID_INTERVALS  # the spacing rule set this grid, not a cap
        grid = np.sort(np.array(pts + [0.0]))  # t ≥ 0 is the tangent at zero
        worst += cuts.coeff * (float(np.max(np.diff(grid))) / 2.0) ** 2
    assert worst <= budget * (1 + 1e-9)

    reach = 1.5 * data.drift_band * r.V  # per class, as _initial_grid bounds it
    rng = np.random.default_rng(11)
    for dev in rng.uniform(-reach, reach, size=(12, 2)):
        _min_t_at(cuts, dev)
        assert cuts.gap() <= budget + 1e-3


def test_initial_grid_size_is_bounded_both_ways():
    data, r = _two_asset_book()
    L = np.eye(2)
    assert all(len(pts) == _MIN_GRID_INTERVALS for pts in _initial_grid(L, r, data, coeff=1e-18))
    assert all(len(pts) == _MAX_GRID_INTERVALS for pts in _initial_grid(L, r, data, coeff=1.0))


def test_factor_reproduces_sigma():
    """L·Lᵀ must equal Σ, and the coefficient must be the CRRA one."""
    data, r = _two_asset_book()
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

    # Cannot beat the true optimum (up to the conic solver's accuracy)…
    assert achieved >= best - 0.05
    # …and the certificate, a dollar bound from the proof plus the
    # tangent gap, says it gets this close.
    assert achieved <= best + DRIFT_LIN_TOL + 0.05


def _no_drift_penalty(data):
    """The same problem with a CMA and zero risk aversion: nothing to linearize."""
    cma = CapitalMarketAssumptions(
        assets={"US": AssetCMA(mu=0.07, sigma=0.16), "Bonds": AssetCMA(mu=0.03, sigma=0.05)},
        correlations={"US_Bonds": -0.1})
    return replace(data, config=replace(data.config, cma=cma, risk_aversion=0.0))


_VERIFIED = r"verified: within \$(\d+\.\d\d) of optimal \(HiGHS bound, consistent with SCIP\)"


@pytest.mark.parametrize("variant, prefix", [
    (lambda data: data, ""),
    (_no_drift_penalty, ""),
    (lambda data: replace(data, minimum_turnover=True), "minimum turnover; "),
], ids=["drift cuts", "no drift penalty", "minimum turnover"])
def test_every_mixed_integer_path_is_solved_twice_and_proven_within_the_tolerance(variant, prefix):
    data, tv, so, efg = _small_problem()
    note = build_and_solve(variant(data), tv, so, efg).verification
    proven = re.fullmatch(re.escape(prefix) + _VERIFIED, note)
    assert proven, note
    assert float(proven.group(1)) <= DRIFT_LIN_TOL


def test_a_plan_inside_the_expected_range_is_proven_in_one_round(monkeypatch):
    """No refinement round: the proof runs once on the first plan."""
    rounds = []
    cross_check = solver_mod._cross_check

    def counted(problem, model_gap=None):
        rounds.append(model_gap())
        return cross_check(problem, model_gap)

    monkeypatch.setattr(solver_mod, "_cross_check", counted)
    data, tv, so, efg = _small_problem()
    result = build_and_solve(data, tv, so, efg)
    assert result.verification.startswith("verified: ")
    assert len(rounds) == 1
    assert rounds[0] <= _SEED_SHARE * DRIFT_LIN_TOL + 1e-3


def test_a_scip_stall_still_returns_a_plan_proven_by_highs_alone(monkeypatch):
    """SCIP reaching its limit with no plan must not cost the whole proposal."""
    monkeypatch.setattr(solver_mod, "_scip_solve", lambda problem: True)  # gave up, ruled nothing out
    data, tv, so, efg = _small_problem()
    stalled = build_and_solve(data, tv, so, efg)
    assert re.fullmatch(r"unverified: SCIP found no plan; HiGHS alone proves its plan "
                        r"within \$\d+\.\d\d of optimal", stalled.verification), stalled.verification
    assert stalled.solver_status == cp.OPTIMAL
    monkeypatch.undo()
    both = build_and_solve(data, tv, so, efg)
    # Each is within the tolerance of the same optimum (net_tax_change is the exact objective).
    assert float(stalled.net_tax_change) == pytest.approx(float(both.net_tax_change), abs=DRIFT_LIN_TOL)
