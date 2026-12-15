"""Covariance inputs and class-risk reporting."""


import numpy as np

from ..constants import NEAR_LT_THRESHOLD_DAYS
from .types import OptLot, ProblemData, _Rates


def _effective_gain_rate(lot: OptLot, rate_st: float, rate_lt: float,
                         threshold: int = NEAR_LT_THRESHOLD_DAYS) -> float:
    """Price a sale on its actual date; waiting does not change today's rate."""
    if lot.is_long_term:
        return rate_lt
    return rate_st


def _drift_sigma(d: ProblemData) -> np.ndarray | None:
    """Annual return covariance matrix over d.classes, from the CMA.

    Σ[i,j] = ρ_ij σ_i σ_j using capital_market_assumptions sigmas and
    correlations. Returns None when the config carries no CMA or any
    asset class is missing from it (callers fall back to the legacy
    identity penalty). Eigenvalues are clipped at zero to keep
    the matrix PSD despite floating-point noise.
    """
    cma = d.config.cma
    if cma is None or not d.classes:
        return None
    if any(cls not in cma.assets for cls in d.classes):
        return None
    n = len(d.classes)
    sigma = np.array([cma.assets[cls].sigma for cls in d.classes])
    corr = np.eye(n)
    for i, a in enumerate(d.classes):
        for j, b in enumerate(d.classes):
            if i == j:
                continue
            rho = cma.correlations.get(
                f"{a}_{b}", cma.correlations.get(f"{b}_{a}", 0.0))
            corr[i, j] = rho
    cov = corr * np.outer(sigma, sigma)
    eigvals, eigvecs = np.linalg.eigh(cov)
    return eigvecs @ np.diag(np.clip(eigvals, 0.0, None)) @ eigvecs.T


def _drift_penalty_coeff(r: _Rates, d: ProblemData) -> float:
    """Dollar coefficient on the quadratic form devᵀΣdev.

    penalty ($) = (risk_aversion / 2) · devᵀΣdev / V · duration
                = (RRA / 2) · V · σ²_active · duration

    The certainty-equivalent wealth cost of carrying the post-trade
    active risk (standard CRRA second-order approximation), accrued
    over the years the deviation persists before flows correct it.
    That is the number a one-shot tax bill should be weighed against.
    """
    if r.V <= 0:
        return 0.0
    return (d.config.risk_aversion / 2.0) * d.config.drift_duration_years / r.V


def _drift_penalty_value(dev: np.ndarray, r: _Rates, d: ProblemData) -> float:
    """Realized drift penalty in dollars for a solved deviation vector."""
    sigma = _drift_sigma(d)
    if sigma is None:
        gamma = _LEGACY_GAMMA_TILDE / r.V if r.V > 0 else 1.0
        return gamma * float(dev @ dev)
    return _drift_penalty_coeff(r, d) * float(dev @ sigma @ dev)


# Identity-weighted fallback for configs without capital market
# assumptions (mainly unit-test fixtures). Pre-CMA calibration.
_LEGACY_GAMMA_TILDE = 0.1
