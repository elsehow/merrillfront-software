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
solve, and their agreement (solver._cross_check) is the independent
verification the ill-scaled MIQP could never have.

The certificate: tangents UNDER-approximate the penalty, so the MILP
optimum is a lower bound on the true MIQP optimum (minimization). The
incumbent evaluated under the exact quadratic is an upper bound.
gap() is their difference at the incumbent, and it bounds the
incumbent's suboptimality. refine() adds a tangent at the incumbent's
own y, which makes the model exact there — Kelley's cutting-plane
method on a parabola — so solver.py drives the gap below
DRIFT_LIN_TOL in a few 0.1s re-solves.

Scaling note: the solver never sees c alone, only the products 2cp
and cp² with p at dollar scale — mid-range coefficients, with t in
dollars. This is the unit fix. Rescaling C11 itself to fractions of V
would have pushed 1e-7 coefficients INTO the constraint rows.
"""

from dataclasses import dataclass

import cvxpy as cp
import numpy as np

from .objective import _LEGACY_GAMMA_TILDE, _drift_penalty_coeff, _drift_sigma
from .types import ProblemData, _Rates

# Maximum under-approximation ($) tolerated at the accepted incumbent.
# Below this, the linearized objective and the exact quadratic agree to
# less than solver noise.
DRIFT_LIN_TOL = 1.0

# Safety cap on refinement rounds. Convergence is geometric; typical
# instances need 0-5 rounds.
MAX_REFINEMENTS = 30

# Tangents per factor in the initial grid (before refinement).
_INITIAL_GRID_POINTS = 8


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
            for p in pts:
                cons.append(self.t[i] >= 2.0 * c * p * self.y[i] - c * p * p)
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
        points=_initial_grid(L, r, d),
    )


def _initial_grid(L: np.ndarray, r: _Rates, d: ProblemData) -> list[list[float]]:
    """Symmetric tangent grid per factor over the reachable |y| range.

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
    grids: list[list[float]] = []
    for i in range(L.shape[1]):
        ymax = float(np.abs(L[:, i]) @ devmax)
        # Odd linspace count puts a point at 0, where the tangent is the
        # trivial t ≥ 0 already implied by nonneg=True — drop it.
        pts = np.linspace(-ymax, ymax, _INITIAL_GRID_POINTS + 1)
        grids.append([float(p) for p in pts if abs(p) > 1e-9])
    return grids
