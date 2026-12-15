"""Two solvers check each other through what each has proved, in dollars.

SCIP finds a plan and HiGHS proves a bound. Any plan's value is an upper
bound on the optimum and any proven bound a lower one, so the only
contradiction is a plan that lies below the other solver's bound. Two
plans that merely differ are not one: a solver stopped by its limit, or
by a gap measured relative to a large objective, holds a worse plan and
claims nothing about a better one. These tests pin that reading, the
dollar gap the proof stops on, and that the plan reported on is the plan
returned.
"""

import math
from itertools import product

import cvxpy as cp
import numpy as np
import pytest

import src.planner.optimizer.solver as solver_mod
from src.planner.constants import PROOF_ABS_GAP
from src.planner.optimizer.drift_linearization import _SEED_SHARE, DRIFT_LIN_TOL
from src.planner.optimizer.solver import (
    HIGHS_PROOF_OPTIONS,
    VERIFY_TOL,
    _Claim,
    _cross_check,
    _highs_claim,
    _judge,
    _scip_solve,
)

UNPROVEN = -math.inf
WORTH = np.array([60.0, 100.0, 120.0, 75.0, 40.0])
SIZE = np.array([10.0, 20.0, 30.0, 15.0, 5.0])
ROOM = 50.0
FIXED = 5000.0  # a cost no choice changes: the objective's constant


def _selection() -> tuple[cp.Variable, cp.Problem]:
    """Take the invented lots worth the most that fit in the room."""
    take = cp.Variable(len(WORTH), boolean=True)
    return take, cp.Problem(cp.Minimize(FIXED - WORTH @ take), [SIZE @ take <= ROOM])


def _best_by_enumeration() -> tuple[float, tuple[float, ...]]:
    fits = [choice for choice in product([0.0, 1.0], repeat=len(WORTH)) if SIZE @ np.array(choice) <= ROOM]
    best = min(fits, key=lambda choice: FIXED - WORTH @ np.array(choice))
    return float(FIXED - WORTH @ np.array(best)), best


def _scip_solved() -> tuple[cp.Variable, cp.Problem]:
    take, problem = _selection()
    assert _scip_solve(problem) and problem.status == cp.OPTIMAL
    return take, problem


# ---------------------------------------------------------------------------
# What counts as a contradiction
# ---------------------------------------------------------------------------


def test_a_worse_plan_from_a_solver_that_proved_less_is_not_a_disagreement():
    """HiGHS stopped 8 above SCIP's plan, having ruled out nothing below it."""
    scip = _Claim(value=100.0, bound=UNPROVEN, finished=False)
    highs = _Claim(value=108.0, bound=95.0, finished=True)
    assert _judge(scip, highs) == ("SCIP", None)


def test_a_better_plan_than_an_unfinished_solve_is_not_a_disagreement():
    scip = _Claim(value=108.0, bound=UNPROVEN, finished=False)
    highs = _Claim(value=100.0, bound=99.9, finished=True)
    assert _judge(scip, highs) == ("HiGHS", None)


def test_plans_within_solver_arithmetic_keep_the_proven_one():
    scip = _Claim(value=100.0, bound=100.0, finished=True)
    highs = _Claim(value=100.0 + VERIFY_TOL / 2, bound=100.0, finished=True)
    assert _judge(scip, highs) == ("HiGHS", None)


def test_a_plan_below_the_bound_highs_proved_is_a_disagreement():
    scip = _Claim(value=100.0, bound=UNPROVEN, finished=False)
    highs = _Claim(value=108.0, bound=107.9, finished=True)
    assert _judge(scip, highs) == (
        "SCIP", "DISAGREEMENT: SCIP 100.00 beat HiGHS 108.00; using the SCIP solution")


def test_a_plan_below_the_optimum_scip_reported_is_a_disagreement():
    scip = _Claim(value=108.0, bound=108.0, finished=True)
    highs = _Claim(value=100.0, bound=99.9, finished=True)
    assert _judge(scip, highs) == (
        "HiGHS", "DISAGREEMENT: HiGHS 100.00 beat SCIP 108.00; using the HiGHS solution")


def test_an_unfinished_highs_plan_is_never_the_one_kept():
    scip = _Claim(value=108.0, bound=108.0, finished=True)
    highs = _Claim(value=100.0, bound=90.0, finished=False)
    assert _judge(scip, highs) == (
        "SCIP", "DISAGREEMENT: HiGHS 100.00 beat SCIP 108.00; using the SCIP solution")
    assert _judge(_Claim(value=108.0, bound=UNPROVEN, finished=False), highs) == ("SCIP", None)


# ---------------------------------------------------------------------------
# The proof and its dollar gap
# ---------------------------------------------------------------------------


def test_the_proof_stops_on_dollars_and_fits_inside_the_tolerance():
    """A relative gap would grow with the book; the dollar gap must not.

    A plan inside the seeded tangent range, solved to the proof's gap,
    has to come out verified without another round.
    """
    assert HIGHS_PROOF_OPTIONS["mip_rel_gap"] == 0.0
    assert HIGHS_PROOF_OPTIONS["mip_abs_gap"] == PROOF_ABS_GAP > 0
    assert HIGHS_PROOF_OPTIONS["time_limit"] > 0
    assert PROOF_ABS_GAP + _SEED_SHARE * DRIFT_LIN_TOL <= DRIFT_LIN_TOL


def test_highs_claim_carries_the_objective_constant_and_a_bound_below_its_plan():
    best, _ = _best_by_enumeration()
    _, problem = _selection()
    claim = _highs_claim(problem)
    assert claim.finished
    assert claim.value == pytest.approx(best)
    assert 0.0 <= claim.value - claim.bound <= PROOF_ABS_GAP + 1e-9


def test_an_optimal_linear_program_is_its_own_bound():
    x = cp.Variable(2, nonneg=True)
    problem = cp.Problem(cp.Minimize(x[0] + 2 * x[1] + 7.0), [x[0] + x[1] >= 1])
    claim = _highs_claim(problem)
    assert claim == _Claim(value=pytest.approx(8.0), bound=pytest.approx(8.0), finished=True)


def test_an_infeasible_model_makes_no_claim():
    x = cp.Variable(boolean=True)
    assert _highs_claim(cp.Problem(cp.Minimize(x), [x >= 2])) is None


# ---------------------------------------------------------------------------
# The plan reported on is the plan returned
# ---------------------------------------------------------------------------


def test_cross_check_returns_the_proven_plan_and_how_close_it_is():
    best, choice = _best_by_enumeration()
    take, problem = _scip_solved()
    kept, note = _cross_check(problem)
    assert note == "verified: within $0.00 of optimal (HiGHS bound, consistent with SCIP)"
    assert kept.status == cp.OPTIMAL
    assert kept.value == pytest.approx(best)
    assert tuple(np.round(take.value)) == choice
    assert kept.objective.value == pytest.approx(kept.value)


def test_what_the_model_understates_counts_toward_the_distance():
    _, problem = _scip_solved()
    assert _cross_check(problem, lambda: 0.75)[1] == (
        "verified: within $0.75 of optimal (HiGHS bound, consistent with SCIP)")
    _, problem = _scip_solved()
    assert _cross_check(problem, lambda: 1.25)[1] == "unverified: proven only within $1.25 of optimal"


def _highs_that_overwrites_the_plan(claim):
    def solve(check):
        for variable in check.variables():
            variable.save_value(np.zeros(variable.shape))
        return claim
    return solve


def test_scip_plan_is_put_back_when_highs_stops_at_its_limit(monkeypatch):
    take, problem = _scip_solved()
    plan, value = take.value.copy(), problem.value
    unfinished = _Claim(value=value + 40.0, bound=value - 12.34, finished=False)
    monkeypatch.setattr(solver_mod, "_highs_claim", _highs_that_overwrites_the_plan(unfinished))
    kept, note = _cross_check(problem)
    assert note == "unverified: proven only within $12.34 of optimal (HiGHS reached its limit)"
    assert kept is problem and kept.status == cp.OPTIMAL and kept.value == value
    np.testing.assert_array_equal(take.value, plan)


def test_scip_plan_is_put_back_when_highs_cannot_solve(monkeypatch):
    take, problem = _scip_solved()
    plan = take.value.copy()
    monkeypatch.setattr(solver_mod, "_highs_claim", _highs_that_overwrites_the_plan(None))
    kept, note = _cross_check(problem)
    assert note == "unverified: HiGHS could not solve the model"
    assert kept is problem
    np.testing.assert_array_equal(take.value, plan)


def test_a_disagreement_is_reported_as_one_and_keeps_the_plan_it_names(monkeypatch):
    take, problem = _scip_solved()
    plan, value = take.value.copy(), problem.value
    contradicted = _Claim(value=value + 30.0, bound=value + 29.9, finished=True)
    monkeypatch.setattr(solver_mod, "_highs_claim", _highs_that_overwrites_the_plan(contradicted))
    kept, note = _cross_check(problem)
    assert note == (f"DISAGREEMENT: SCIP {value:,.2f} beat HiGHS {value + 30.0:,.2f}; "
                    "using the SCIP solution")
    assert kept is problem
    np.testing.assert_array_equal(take.value, plan)


# ---------------------------------------------------------------------------
# SCIP without a plan
# ---------------------------------------------------------------------------


def test_scip_ruling_a_plan_out_is_final():
    x = cp.Variable(boolean=True)
    problem = cp.Problem(cp.Minimize(x), [x >= 2])
    assert not _scip_solve(problem)
    assert problem.status == cp.INFEASIBLE


def test_scip_giving_up_before_any_plan_is_not_a_verdict(monkeypatch):
    def gives_up(self, *args, **kwargs):
        raise cp.SolverError("limit reached before any plan")

    monkeypatch.setattr(cp.Problem, "solve", gives_up)
    _, problem = _selection()
    assert _scip_solve(problem)
    assert problem.status is None


def test_highs_alone_supplies_the_plan_scip_could_not_and_is_not_called_verified():
    best, choice = _best_by_enumeration()
    take, problem = _selection()  # never solved: SCIP reached its limit with nothing
    kept, note = _cross_check(problem, lambda: 0.25)
    assert note == "unverified: SCIP found no plan; HiGHS alone proves its plan within $0.25 of optimal"
    assert kept.status == cp.OPTIMAL and kept.value == pytest.approx(best)
    assert tuple(np.round(take.value)) == choice


def test_no_plan_from_either_solver_is_not_solved(monkeypatch):
    _, problem = _selection()
    unfinished = _Claim(value=4800.0, bound=4700.0, finished=False)
    for claim in (None, unfinished):
        monkeypatch.setattr(solver_mod, "_highs_claim", lambda check, claim=claim: claim)
        kept, note = _cross_check(problem)
        assert note == "unverified: not solved"
        assert kept.status not in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE)
