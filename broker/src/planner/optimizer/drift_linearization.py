"""Tangent-cut linearization of the quadratic drift penalty.

Why this exists: the drift penalty is a convex quadratic,
c · devᵀΣdev with c = (RRA/2)·duration/V (objective.py). With dev in
dollars on a multi-million book, the quadratic's coefficients c·Σij
land at 1e-10..5e-9 — at SCIP's numerics/epsilon (1e-9). At that scale
SCIP's presolve made dual reductions that cut off the true optimum
while still reporting `optimal` (see SCIP_PARAMS in solver.py), and no
second free MIQP solver exists to check it: HiGHS rejects the
quadratic outright.

The fix is to hand the solver no quadratic at all. Factor Σ = LLᵀ, so

    c·devᵀΣdev  =  c·‖Lᵀdev‖²  =  Σᵢ c·yᵢ²    with  y = Lᵀ·dev.

Each c·yᵢ² is a 1-D parabola. An epigraph variable tᵢ is bounded below
by tangent lines: for any point p,

    tᵢ  ≥  2cp·yᵢ − cp²

is a GLOBAL lower bound on c·yᵢ², exact at yᵢ = p. Every cut is valid
wherever the optimum lies — placement affects tightness, never
correctness. The model becomes a pure MILP, which SCIP and HiGHS both
solve, so one can check the other (solver._cross_check): the
independent verification the ill-scaled MIQP could never have.

The certificate: tangents UNDER-approximate the penalty, so a lower
bound on the MILP optimum is a lower bound on the true MIQP optimum
(minimization). The incumbent evaluated under the exact quadratic is
an upper bound. gap() is how far the model under-states the incumbent,
and with the solver's own proven gap it bounds the incumbent's
suboptimality; DRIFT_LIN_TOL is the budget for the two together.
refine() adds a tangent at the incumbent's own y, which makes the
model exact there — Kelley's cutting-plane method on a parabola.

A refinement costs a whole MILP solve, minutes on a large book, so the
initial grid is fine enough that an incumbent inside the expected range
needs none (_initial_grid).

Scaling note: the solver never sees c alone, only the products 2cp
and cp² with p at dollar scale — mid-range coefficients, with t in
dollars. This is the unit fix. Rescaling C11 itself to fractions of V
would have pushed 1e-7 coefficients INTO the constraint rows.
"""

import math
from dataclasses import dataclass

import cvxpy as cp
import numpy as np

from .objective import _LEGACY_GAMMA_TILDE, _drift_penalty_coeff, _drift_sigma
from .types import ProblemData, _Rates

# Dollars an accepted plan may sit above the true optimum: what the
# tangent model under-states at the incumbent plus what the solver left
# unproven (solver.PROOF_ABS_GAP).
DRIFT_LIN_TOL = 1.0

# Safety cap on refinement rounds. Convergence is geometric, and the
# initial grid makes a round rare.
MAX_REFINEMENTS = 30

# Share of DRIFT_LIN_TOL the initial grid may under-state anywhere in
# the expected range. The remainder covers the solver's proven gap.
_SEED_SHARE = 0.65

# Intervals per factor in the initial grid: at least the first, however
# small the range, and at most the second, however large. Past the cap
# the grid is coarser than _SEED_SHARE asks and refinement makes up the
# difference.
_MIN_GRID_INTERVALS = 8
_MAX_GRID_INTERVALS = 2000


@dataclass
class DriftCuts:
    """Epigraph model tᵢ ≥ c·yᵢ² of the drift penalty, grown by refine().

    y and t are solver variables; points holds the tangent locations per
    factor. constraints() materializes the current cut set — the caller
    rebuilds the cvxpy Problem after each refine().
    """

    drift_dev: cp.Variable
    L: np.ndarray  # Σ = L·Lᵀ; y == Lᵀ·drift_dev
    coeff: float  # c — dollars per unit of Σyᵢ²
    y: cp.Variable
    t: cp.Variable  # dollars; the objective adds cp.sum(t)
    points: list[list[float]]

    def penalty_term(self) -> cp.Expression:
        return cp.sum(self.t)

    def constraints(self) -> list:
        cons = [self.y == self.L.T @ self.drift_dev]
        c = self.coeff
        for i, pts in enumerate(self.points):
            if pts:  # one vector constraint per factor: a row per tangent
                p = np.asarray(pts, dtype=float)
                cons.append(self.t[i] >= self.y[i] * (2.0 * c * p) - c * p * p)
        return cons

    def exact_penalty(self) -> float:
        """c·Σyᵢ² at the incumbent — equals the exact quadratic penalty."""
        yv = np.asarray(self.y.value, dtype=float)
        return self.coeff * float(yv @ yv)

    def gaps(self) -> np.ndarray:
        """Per-factor under-approximation ($) at the incumbent."""
        yv = np.asarray(self.y.value, dtype=float)
        tv = np.asarray(self.t.value, dtype=float)
        return np.clip(self.coeff * yv**2 - tv, 0.0, None)

    def gap(self) -> float:
        return float(np.sum(self.gaps()))

    def refine(self) -> bool:
        """Add a tangent at the incumbent wherever the model is loose."""
        added = False
        share = DRIFT_LIN_TOL / (2 * max(1, len(self.points)))
        yv = np.asarray(self.y.value, dtype=float)
        for i, g in enumerate(self.gaps()):
            if g <= share:
                continue
            self.points[i].append(float(yv[i]))
            added = True
        return added


def build_drift_cuts(
    drift_dev: cp.Variable, r: _Rates, d: ProblemData,
) -> DriftCuts | None:
    """Factor the penalty and seed the initial tangent grid.

    Returns None when the penalty is identically zero (V ≤ 0 under the
    CMA form) — the caller then omits the drift term entirely.
    """
    sigma = _drift_sigma(d)
    if sigma is None:
        # Legacy identity penalty (configs without a CMA — mainly test
        # fixtures): gamma·Σdevᵢ², i.e. c = gamma and L = I.
        c = _LEGACY_GAMMA_TILDE / r.V if r.V > 0 else 1.0
        L = np.eye(len(d.classes))
    else:
        c = _drift_penalty_coeff(r, d)
        if c == 0.0:
            return None
        eigvals, eigvecs = np.linalg.eigh(sigma)
        L = eigvecs @ np.diag(np.sqrt(np.clip(eigvals, 0.0, None)))
    n = L.shape[1]
    return DriftCuts(
        drift_dev=drift_dev,
        L=L,
        coeff=c,
        y=cp.Variable(n, name="drift_y"),
        t=cp.Variable(n, nonneg=True, name="drift_t"),
        points=_initial_grid(L, r, d, c),
    )


def _initial_grid(L: np.ndarray, r: _Rates, d: ProblemData, coeff: float) -> list[list[float]]:
    """Symmetric tangent grid per factor over the reachable |y| range.

    A tangent at p under-states c·y² by c·(y − p)², so tangents `step`
    apart leave at most c·(step/2)² between them. The spacing gives each
    factor an equal part of _SEED_SHARE·DRIFT_LIN_TOL, so an incumbent
    inside the range is accepted without a refinement round.

    The range estimate only affects how many refinements the loop needs
    — every tangent is a valid global bound (module docstring) — so a
    generous bound is fine. Per class, |dev| is bounded by the C11 band
    or the current drift, whichever is wider.
    """
    devmax = np.array([
        1.5 * max(
            abs(float(d.allocation.get(cls, 0))
                - float(d.target_pct.get(cls, 0)) * r.V),
            d.drift_band * r.V,
        ) + 1.0
        for cls in d.classes
    ])
    factors = L.shape[1]
    step = 2.0 * math.sqrt(_SEED_SHARE * DRIFT_LIN_TOL / (factors * coeff))
    grids: list[list[float]] = []
    for i in range(factors):
        ymax = float(np.abs(L[:, i]) @ devmax)
        intervals = min(_MAX_GRID_INTERVALS, max(_MIN_GRID_INTERVALS, math.ceil(2.0 * ymax / step)))
        # An even interval count puts a point at 0, where the tangent is
        # the trivial t ≥ 0 already implied by nonneg=True — drop it.
        pts = np.linspace(-ymax, ymax, intervals + 1)
        grids.append([float(p) for p in pts if abs(p) > 1e-9])
    return grids
