"""Objective function terms for the Stage 1 MIP."""

import cvxpy as cp
import numpy as np

from ..constants import CASH_DRAG_RATE, NEAR_LT_THRESHOLD_DAYS
from .constraints import cv_absorbed_rate, sell_proceeds_expr
from .costs import _buy_cost_rate, _consol_txn_cost, _txn_cost
from .types import OptLot, ProblemData, _Rates, _Vars


def _effective_gain_rate(lot: OptLot, rate_st: float, rate_lt: float,
                         threshold: int = NEAR_LT_THRESHOLD_DAYS) -> float:
    """Price a sale on its actual date; waiting does not change today's rate."""
    if lot.is_long_term:
        return rate_lt
    return rate_st


def _obj_consolidation(v: _Vars, r: _Rates, d: ProblemData) -> list:
    """Gain tax + txn costs for consolidation.

    gain_deferral_credit (0 under a US step-up) nets out the PV of the
    deemed-disposition tax each realized gain dollar extinguishes.

    The ST/LT-split pricing here (SymbolInfo.st_gain at rate_st,
    lt_gain at rate_lt) was always correct — and execution now matches
    it: assemble_plan emits sell orders for every gain lot of a
    consolidated symbol (loss lots ride on harvest via C4), so the tax
    charged here is the tax the plan actually incurs.
    """
    terms = []
    if d.symbols_list:
        # Per-symbol gain tax minus simplification value
        gain_tax_coeff = np.array([
            float(d.symbol_infos[s].st_gain) * r.rate_st
            + float(d.symbol_infos[s].lt_gain) * r.rate_lt
            - r.gain_deferral_credit * float(d.symbol_infos[s].total_gain)
            - d.simplification_value
            for s in d.symbols_list
        ])
        terms.append(gain_tax_coeff @ v.consol)

        # Consolidation transaction costs
        consol_txn = np.array([
            _consol_txn_cost(d.symbol_infos[s], d.config) for s in d.symbols_list
        ])
        terms.append(consol_txn @ v.consol)
    return terms


def _obj_harvest_value(v: _Vars, r: _Rates, d: ProblemData) -> list:
    """Tax value of harvesting ETF and stock losses."""
    terms = []
    # Loss value — character-specific rates per IRS netting rules:
    # ST losses offset ST gains first (saving rate_st), LT losses offset
    # LT gains first (saving rate_lt).
    if d.etf_loss_lots:
        etf_cv = np.array([
            r.cv_lt if lot.is_long_term else r.cv_st for lot in d.etf_loss_lots
        ])
        etf_pnl = np.array([float(abs(lot.pnl)) for lot in d.etf_loss_lots])
        terms.append(-(etf_cv * etf_pnl) @ v.sell)

    if d.stk_loss_lots:
        stk_cv = np.array([
            r.cv_lt if lot.is_long_term else r.cv_st for lot in d.stk_loss_lots
        ])
        stk_pnl = np.array([float(abs(lot.pnl)) for lot in d.stk_loss_lots])
        terms.append(-(stk_cv * stk_pnl) @ v.harvest)
    return terms


def _obj_absorption(v: _Vars, r: _Rates, d: ProblemData) -> list:
    """Absorption cost + absorbed credit."""
    terms = []
    # Absorption cost — losses consumed by absorbing gains lose their
    # carryforward value (gross of the basis-reset penalty; see
    # constraints.cv_absorbed_rate). Mandatory netting is C7b's job.
    terms.append(cv_absorbed_rate(r, d) * v.absorbed)

    # Absorbed credit
    terms.append(-r.blended_gain_rate * v.absorbed)
    return terms


def _obj_txn_costs(v: _Vars, d: ProblemData) -> list:
    """ETF sell, stock harvest, buy txn costs."""
    terms = []
    # ETF transaction costs
    if d.etf_loss_lots:
        sell_txn = np.array([
            _txn_cost(lot.market_value, lot.quantity, d.config)
            for lot in d.etf_loss_lots
        ])
        terms.append(sell_txn @ v.sell)

    # Stock harvest transaction costs
    if d.stk_loss_lots:
        harvest_txn = np.array([
            _txn_cost(lot.market_value, lot.quantity, d.config)
            for lot in d.stk_loss_lots
        ])
        terms.append(harvest_txn @ v.harvest)

    if v.buy is not None:
        terms.append(_buy_cost_rate(d.config) * cp.sum(v.buy))
    return terms


def _obj_rebalancing(v: _Vars, r: _Rates, d: ProblemData) -> list:
    """Rebal tax cost/benefit + txn costs."""
    terms = []
    if d.etf_rebal_lots:
        # Tax cost of selling gain lots, net of the PV of the future
        # (deemed-disposition) tax the sale extinguishes — zero under a
        # US step-up, where deferral escapes the tax entirely.
        rebal_tax_cost = np.array([
            (_effective_gain_rate(lot, r.rate_st, r.rate_lt)
             - r.gain_deferral_credit) * max(0.0, float(lot.pnl))
            for lot in d.etf_rebal_lots
        ])
        terms.append(rebal_tax_cost @ v.rebal)

        # Tax benefit of selling loss lots (TLH via rebalancing)
        rebal_tax_benefit = np.array([
            (r.cv_lt if lot.is_long_term else r.cv_st) * float(abs(lot.pnl))
            if float(lot.pnl) < 0 else 0.0
            for lot in d.etf_rebal_lots
        ])
        terms.append(-rebal_tax_benefit @ v.rebal)

        # Transaction costs
        rebal_txn = np.array([
            _txn_cost(lot.market_value, lot.quantity, d.config)
            for lot in d.etf_rebal_lots
        ])
        terms.append(rebal_txn @ v.rebal)
    return terms



def _drift_sigma(d: ProblemData) -> np.ndarray | None:
    """Annual return covariance matrix over d.classes, from the CMA.

    Σ[i,j] = ρ_ij σ_i σ_j using capital_market_assumptions sigmas and
    correlations. Returns None when the config carries no CMA or any
    asset class is missing from it (callers fall back to the legacy
    identity penalty). Eigenvalues are clipped at zero so cvxpy accepts
    the matrix as PSD despite floating-point noise.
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
# assumptions (mainly unit-test fixtures). Pre-CMA calibration; see
# _obj_drift_penalty for the covariance form used in production.
_LEGACY_GAMMA_TILDE = 0.1


def _obj_drift_penalty(v: _Vars, r: _Rates, d: ProblemData) -> list:
    """Certainty-equivalent active-risk penalty (covariance-weighted).

    Moehle et al. (2021) eq. (4) penalizes γ_risk (h − h_b)ᵀ V (h − h_b)
    with V a covariance matrix (Barra USE4 in their §6.1); Goldberg,
    Hand & Cai (2019) Formula (1) does the same with Barra USSLOWL.
    Neither derives γ — both tune it to a tracking-error budget. Here
    the coefficient is derived instead: (RRA/2)·devᵀΣdev/V is the CRRA
    certainty-equivalent dollar cost per year of the active risk, and
    multiplying by drift_duration_years converts it to the horizon a
    one-time tax cost is compared against. Σ comes from the config's
    capital_market_assumptions. The knobs (risk_aversion,
    drift_duration_years) are preferences with literature anchors, not
    free parameters.

    This implements Dammon-Spatt-Zhang (2001)'s partial-rebalancing
    band: gains are realized exactly when the marginal diversification
    benefit over the drift horizon exceeds the marginal tax cost.

    Refs: Moehle, Kochenderfer, Boyd & Ang (2021), JOTA 189:364-383;
    Goldberg, Hand & Cai (2019), FAJ 75(2); Dammon, Spatt & Zhang
    (2001), RFS 14(3):583-616.
    """
    terms = []
    if v.drift_dev is None:
        return terms

    sigma = _drift_sigma(d)
    if sigma is None:
        gamma = _LEGACY_GAMMA_TILDE / r.V if r.V > 0 else 1.0
        terms.append(gamma * cp.sum_squares(v.drift_dev))
        return terms

    coeff = _drift_penalty_coeff(r, d)
    terms.append(coeff * cp.quad_form(v.drift_dev, cp.psd_wrap(sigma)))
    return terms


def _obj_cash_drag(v: _Vars, d: ProblemData) -> list:
    """Penalize leaving cash idle.

    Cash above min_cash_reserve earns nothing while bonds earn ~4.5%.
    The opportunity cost per dollar of idle cash is the bond yield per
    quarter.

    Without this term, the optimizer treats cash as "free" and leaves sell
    proceeds uninvested when all classes are within their drift bands.

    Idle cash is available_cash + sell_proceeds − buys − min_reserve, so
    (dropping the decision-free constants) the charge is
    CASH_DRAG_RATE × (proceeds − buys). Charging only −rate×buys is NOT
    equivalent when sells are endogenous: it pays the reward on buy
    dollars manufactured by selling, so a same-symbol sell-and-rebuy
    round trip nets rate − txn_costs per dollar of pure in-model profit
    (the $452K VGSH sleeve was churned for a fake ~$270 this way). In
    this form a round trip cancels exactly, while deploying pre-existing
    cash keeps the reward. On large plans the term is NOT negligible, so
    _extract_results strips its net value from the reported numbers.
    """
    terms = []
    if v.buy is None:
        return terms

    terms.append(CASH_DRAG_RATE * (sell_proceeds_expr(v, d) - cp.sum(v.buy)))
    return terms


def _obj_new_ticker(v: _Vars, d: ProblemData) -> list:
    """Cost of each ticker the plan opens (C16).

    Priced at the simplification credit so the two are one unit of
    account: consolidating a name earns it, opening a swap target pays
    it. Floored at $1 so a zero simplification setting still breaks the
    tie in favour of the fund already held.
    """
    if v.opens is None:
        return []
    return [max(d.simplification_value, 1.0) * cp.sum(v.opens)]


def _build_objective(
    v: _Vars,
    r: _Rates,
    d: ProblemData,
    drift_terms: list | None = None,
    joint_term=None,
) -> cp.Minimize:
    """Build the objective: minimize net tax cost + tracking error.

    Joint formulation following Moehle et al. (2021) — tax liability
    and tracking error in a single objective.

    drift_terms overrides the drift-penalty terms. None means the exact
    quadratic (_obj_drift_penalty) — the continuous Clarabel path. The
    MILP path passes the tangent-cut epigraph term from
    drift_linearization instead, so the model handed to SCIP and HiGHS
    is linear.
    """
    if drift_terms is None:
        drift_terms = _obj_drift_penalty(v, r, d)
    from .composition import drift_penalty as _company_drift_penalty
    drift_terms = list(drift_terms) + _company_drift_penalty(v, d)
    if joint_term is not None:
        # The joint ledger replaces ALL legacy tax/absorption terms.
        # Keep actual trading costs and the explicitly priced preference.
        terms = [joint_term] + _obj_txn_costs(v, d)
        for lots, variable in ((d.etf_rebal_lots, v.rebal),):
            if lots:
                terms.append(np.array([_txn_cost(l.market_value, l.quantity, d.config) for l in lots]) @ variable)
        if d.symbols_list:
            terms.append(np.array([sum(_txn_cost(l.market_value, l.quantity, d.config)
                                        for l in d.symbol_infos[s].gaining_lots)
                                   - d.simplification_value for s in d.symbols_list]) @ v.consol)
        terms += drift_terms + _obj_cash_drag(v, d) + _obj_new_ticker(v, d)
        return cp.Minimize(sum(terms))
    terms = (
        _obj_consolidation(v, r, d)
        + _obj_harvest_value(v, r, d)
        + _obj_absorption(v, r, d)
        + _obj_txn_costs(v, d)
        + _obj_rebalancing(v, r, d)
        + drift_terms
        + _obj_cash_drag(v, d)
        + _obj_new_ticker(v, d)
    )
    return cp.Minimize(sum(terms))
