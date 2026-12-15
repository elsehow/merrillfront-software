"""MIP builder and solver."""

import logging
import math
from collections.abc import Callable
from dataclasses import dataclass
from decimal import Decimal

import cvxpy as cp
import numpy as np

from ..config import Config
from ..constants import (
    CASH_DRAG_RATE, EXPECTED_RETURN, IRS_LOSS_DEDUCTION_LIMIT_FLOAT,
    PROOF_ABS_GAP, PROOF_TIMEOUT, REBAL_DRIFT_BAND, SOLVER_TIMEOUT,
)
from ..tax_engine import TaxEngine
from ..tax_math import compute_carryforward_rates
from .constraints import _build_constraints, absorption_needs_forcing, sell_proceeds_expr
from .costs import _buy_cost_rate, _consol_txn_cost, _txn_cost
from .drift_linearization import (
    DRIFT_LIN_TOL,
    MAX_REFINEMENTS,
    DriftCuts,
    build_drift_cuts,
)
from .helpers import _extract_actions, _extract_fractional_actions, _mv_in_class
from .objective import _build_objective, _drift_penalty_value, _effective_gain_rate
from .types import (
    LotAction,
    OptLot,
    OptimizerResult,
    ProblemData,
    SymbolInfo,
    _Rates,
    _Vars,
)

logger = logging.getLogger(__name__)


# SCIP settings — defaults plus a time limit, and that is deliberate.
#
# The former quadratic drift penalty placed coefficients near SCIP's numeric
# tolerance. drift_linearization.py uses a MILP instead. Every solve is checked
# independently against HiGHS (_cross_check below), and the dominance regression
# verifies that a restricted feasible set cannot improve the certified optimum.
# Keep SCIP's default presolve and dual reductions on this formulation.
SCIP_PARAMS = {
    "limits/time": SOLVER_TIMEOUT,
}

# HiGHS settings for the proof. It stops on a dollar gap, never a
# relative one: a relative gap is measured against the solver's own
# objective, which grows with the book, so on a large book two sound
# solves could stop dollars apart and read as a disagreement. The
# thread count is fixed so the search does not follow the host's.
HIGHS_PROOF_OPTIONS = {
    "time_limit": PROOF_TIMEOUT,
    "mip_abs_gap": PROOF_ABS_GAP,
    "mip_rel_gap": 0.0,
    "threads": 3,
    "parallel": "on",
}

_OK_STATUSES = (cp.OPTIMAL, cp.OPTIMAL_INACCURATE)

# highspy's kSolutionStatusFeasible, as HighsInfo.primal_solution_status reports it.
_HIGHS_FEASIBLE_POINT = 2

# Dollars of solver arithmetic (feasibility and integrality tolerances)
# allowed between one solver's plan and the other's bound. Past this,
# one of them claims an optimum the other's plan beats: the bug class
# _cross_check exists to catch.
VERIFY_TOL = 2.50

# Dollars the tangent model may under-state the accepted plan, once the
# proof's own gap is taken out of the budget.
_MODEL_GAP_BUDGET = DRIFT_LIN_TOL - PROOF_ABS_GAP

# Pure-QP path (no binaries). Clarabel's default 1e-8 tolerances are
# unreachable on this scaling — a 1e-10 quadratic coefficient against
# dollar-scale variables — and it returns `user_limit` with a slightly
# infeasible point (rebal fraction 1.03 observed). 1e-6 is far below
# solver noise in dollars; SCS backs it up.
_CLARABEL_SETTINGS = {"tol_gap_abs": 1e-6, "tol_gap_rel": 1e-6, "tol_feas": 1e-6}


@dataclass(frozen=True)
class _Claim:
    """What one solver reports for a MILP it was given to minimize."""

    value: float  # objective of its own plan
    bound: float  # the lowest optimum it has not ruled out; -inf when it proved nothing
    finished: bool  # it stopped on its own gap, not on a limit


def _scip_solve(problem: cp.Problem) -> bool:
    """Solve with SCIP. False when SCIP rules a plan out.

    A limit reached before any plan is not a verdict. cvxpy raises
    then; the problem is left unsolved instead, and _cross_check gives
    HiGHS the model.
    """
    try:
        problem.solve(solver=cp.SCIP, scip_params=SCIP_PARAMS, verbose=False)
    except cp.SolverError:
        return True
    return problem.status not in cp.settings.INF_OR_UNB


def _scip_claim(problem: cp.Problem) -> _Claim | None:
    """SCIP's plan and what it proved; None when it has no plan."""
    if problem.status not in _OK_STATUSES:
        return None
    proven = problem.status == cp.OPTIMAL  # stopped by a limit, it claims no bound
    return _Claim(value=problem.value, bound=problem.value if proven else -math.inf, finished=proven)


def _highs_claim(problem: cp.Problem) -> _Claim | None:
    """Solve with HiGHS and read its plan's value and proven bound.

    On return the variables hold HiGHS's plan. None when HiGHS has no
    plan or no usable bound to report.
    """
    try:
        problem.solve(solver=cp.HIGHS, verbose=False, highs_options=HIGHS_PROOF_OPTIONS)
    except (cp.SolverError, ValueError):
        return None
    info = problem.solver_stats.extra_stats if problem.solver_stats else None
    if problem.status not in (*_OK_STATUSES, cp.USER_LIMIT) or info is None or not info.valid:
        return None
    if (info.primal_solution_status != _HIGHS_FEASIBLE_POINT
            or problem.value is None or not math.isfinite(problem.value)):
        return None  # stopped before it found a plan
    finished = problem.status == cp.OPTIMAL
    if problem.is_mixed_integer():
        # Both figures leave out the objective's constant, so only their
        # difference carries over to problem.value.
        gap = info.objective_function_value - info.mip_dual_bound
    else:
        gap = 0.0 if finished else math.inf  # an optimal LP is its own bound
    if math.isnan(gap) or gap < -1e-6 * max(1.0, abs(info.objective_function_value)):
        return None  # a bound above its own plan is no bound
    return _Claim(value=problem.value, bound=problem.value - max(0.0, gap), finished=finished)


def _judge(scip: _Claim, highs: _Claim) -> tuple[str, str | None]:
    """Which solver's plan to keep, and the contradiction between them if any.

    Any plan's value is an upper bound on the optimum and any proven
    bound a lower one, whichever solver they come from. A plan below
    the other solver's bound therefore means one of the two is wrong.
    Plans that merely differ do not: a solver stopped by its limit
    holds a worse plan and claims nothing. A plan HiGHS did not finish
    is never kept; the result must come from a completed solve.
    """
    if highs.value < scip.bound - VERIFY_TOL:
        keep = "HiGHS" if highs.finished else "SCIP"
        return keep, (f"DISAGREEMENT: HiGHS {highs.value:,.2f} beat SCIP "
                      f"{scip.value:,.2f}; using the {keep} solution")
    if scip.value < highs.bound - VERIFY_TOL:
        return "SCIP", (f"DISAGREEMENT: SCIP {scip.value:,.2f} beat HiGHS "
                        f"{highs.value:,.2f}; using the SCIP solution")
    if highs.finished and highs.value <= scip.value + VERIFY_TOL:
        return "HiGHS", None
    return "SCIP", None


def _cross_check(
    problem: cp.Problem,
    model_gap: Callable[[], float] | None = None,
) -> tuple[cp.Problem, str]:
    """Have HiGHS check the MILP SCIP was given and prove how good the kept plan is.

    Independent verification: SCIP and HiGHS share no code, so a plan
    from one that respects the bound proved by the other is strong
    evidence the optimum is real — the evidence a single solver's
    self-reported `optimal` is not (see SCIP_PARAMS above for the
    failure that proved it).

    The note says how far the kept plan can be from the optimum: its
    value less the bound HiGHS proved, plus model_gap() — what the
    model under-states at that plan (the drift tangents; nothing for an
    exact model). Within DRIFT_LIN_TOL it is verified.

    Where SCIP found no plan before its limit, a plan HiGHS finished is
    returned with its own proof. One solver vouching for itself is not
    verification, and the note says so.

    cvxpy overwrites variable values on every solve. HiGHS therefore
    solves a second problem over the same variables, and SCIP's plan is
    put back when it is the one kept. Returns the problem whose solve
    produced the kept plan — its status and value describe the plan the
    variables hold — and the note for OptimizerResult.verification.
    """
    scip = _scip_claim(problem)
    check = cp.Problem(problem.objective, problem.constraints)
    if scip is None:
        highs = _highs_claim(check)
        if highs is None or not highs.finished:
            return check, "unverified: not solved"
        within = highs.value - highs.bound + (model_gap() if model_gap else 0.0)
        return check, ("unverified: SCIP found no plan; HiGHS alone proves its plan "
                       f"within ${within:,.2f} of optimal")
    scip_plan = [(variable, np.array(variable.value)) for variable in problem.variables()]
    highs = _highs_claim(check)
    keep, disagreement = ("SCIP", None) if highs is None else _judge(scip, highs)
    if keep == "SCIP":
        for variable, value in scip_plan:
            variable.save_value(value)
    kept = problem if keep == "SCIP" else check
    if highs is None:
        return kept, "unverified: HiGHS could not solve the model"
    if disagreement:
        logger.warning("optimizer %s", disagreement)
        return kept, disagreement
    within = max(0.0, kept.value - highs.bound) + (model_gap() if model_gap else 0.0)
    if within <= DRIFT_LIN_TOL:
        return kept, f"verified: within ${within:,.2f} of optimal (HiGHS bound, consistent with SCIP)"
    limit = "" if highs.finished else " (HiGHS reached its limit)"
    return kept, f"unverified: proven only within ${within:,.2f} of optimal{limit}"


def _solve_with_drift_cuts(
    objective: cp.Minimize,
    base_constraints: list,
    cuts: DriftCuts,
) -> tuple[cp.Problem, list, str]:
    """Solve the linearized MILP and prove the plan against the exact penalty.

    Each round SCIP solves the MILP and _cross_check has HiGHS bound it.
    The tangents under-state the true quadratic penalty, so a lower
    bound on the MILP is a lower bound on the true MIQP optimum, and
    the plan's exact value is at most its MILP value plus cuts.gap().
    The proven gap and cuts.gap() together are the CERTIFICATE: within
    DRIFT_LIN_TOL the plan is within a dollar of the true optimum.

    A round is repeated only where the tangent model is loose at the
    plan it produced; a tangent is added there first. The initial grid
    (drift_linearization._initial_grid) makes that rare.

    Returns (problem, constraints_with_cuts, verification) — the
    constraint list includes the final cut set, which the _lp_resolve
    diagnostic path needs.
    """
    problem = None
    cs = base_constraints
    verification = "unverified: not solved"
    for attempt in range(MAX_REFINEMENTS):
        last = attempt == MAX_REFINEMENTS - 1
        cs = base_constraints + cuts.constraints()
        problem = cp.Problem(objective, cs)
        if not _scip_solve(problem):
            return problem, cs, "unverified: not solved"
        if (problem.status in _OK_STATUSES and not last
                and cuts.gap() > _MODEL_GAP_BUDGET and cuts.refine()):
            continue  # loose where SCIP landed: tighten before paying for the proof
        problem, verification = _cross_check(problem, cuts.gap)
        if (problem.status not in _OK_STATUSES or last
                or cuts.gap() <= _MODEL_GAP_BUDGET or not cuts.refine()):
            break
    return problem, cs, verification


def _create_variables(num_etf_lots: int, num_stk_lots: int, num_symbols: int,
                      num_classes: int, num_buy_symbols: int,
                      num_rebal: int = 0, num_new_symbols: int = 0,
                      force_absorption: bool = False) -> _Vars:
    """Create all decision variables for the MIP (Stage 1).

    Variables are None when their count is 0 — cvxpy raises ValueError
    on cp.Variable(0), so zero-length variables aren't an option. Guards
    elsewhere check data-list emptiness rather than variable nullness.

    The buy variable is sized per buyable symbol (from Moehle Stage 1),
    not per asset class. drift_dev prices allocation in every plan, including buys-only plans.
    """
    return _Vars(
        sell=cp.Variable(num_etf_lots, boolean=True, name="sell") if num_etf_lots > 0 else None,
        harvest=cp.Variable(num_stk_lots, boolean=True, name="harvest") if num_stk_lots > 0 else None,
        consol=cp.Variable(num_symbols, boolean=True, name="consol") if num_symbols > 0 else None,
        buy=cp.Variable(num_buy_symbols, nonneg=True, name="buy") if num_buy_symbols > 0 else None,
        total_losses=cp.Variable(nonneg=True, name="total_losses"),
        total_gains=cp.Variable(nonneg=True, name="total_gains"),
        absorbed=cp.Variable(nonneg=True, name="absorbed"),
        excess_absorbed=cp.Variable(nonneg=True, name="excess_absorbed"),
        # Continuous [0,1] fraction of each rebal lot to sell. Shares are
        # divisible below the lot level and the tax cost of a partial sale
        # is exactly proportional, so there is no reason to force whole
        # lots — the binary version overshot the optimal trim and bought
        # the same symbol back to compensate. Upper bound applied in
        # _build_constraints (C14).
        rebal=cp.Variable(num_rebal, nonneg=True, name="rebal") if num_rebal > 0 else None,
        drift_dev=cp.Variable(num_classes, name="drift_dev") if num_classes > 0 else None,
        opens=cp.Variable(num_new_symbols, boolean=True, name="opens") if num_new_symbols > 0 else None,
        absorb_side=cp.Variable(boolean=True, name="absorb_side") if force_absorption else None,
    )


def _compute_rates(
    config: Config,
    tax_engine: TaxEngine | None,
    expected_income: float,
    symbol_infos: dict[str, SymbolInfo],
    starting_overall: Decimal,
    expected_future_gains: Decimal,
    total_value: Decimal,
    etf_rebal_lots: list[OptLot] = (),
    investment_income: float = 0.0,
) -> _Rates:
    """Compute tax rates, carryforward value, and derived constants.

    The carryforward values (cv_st, cv_lt) are adjusted for the cost basis
    reset penalty: harvesting a loss resets the replacement position's cost
    basis, creating a future LT tax liability. The penalty is discounted by
    the expected holding period.
    """
    if tax_engine:
        opt_rates = tax_engine.optimizer_rates(expected_income, investment_income)
        rate_st = opt_rates.short_term
        rate_lt = opt_rates.long_term
    else:
        rate_st = float(config.tax_rates.short_term)
        rate_lt = float(config.tax_rates.long_term)
    cv_st_dec, cv_lt_dec = compute_carryforward_rates(
        starting_overall=starting_overall,
        expected_future_gains=expected_future_gains,
        rate_st=Decimal(str(rate_st)),
        rate_lt=Decimal(str(rate_lt)),
    )

    # Cost basis reset penalty: each dollar of harvested loss resets cost
    # basis on the replacement, creating rate_lt of future tax. Discounted
    # by expected holding period (longer hold → smaller present-value penalty).
    # Derive discount rate from CMA when available; fall back to constant.
    if config.cma:
        target_w = {c: float(v) for c, v in config.allocations.get(
            config.default_allocation or "target", {}).items()}
        discount_rate = config.cma.portfolio_mu(target_w) if target_w else EXPECTED_RETURN
    else:
        discount_rate = EXPECTED_RETURN
    discount_factor = 1.0 / (1.0 + discount_rate) ** config.expected_holding_years
    cost_basis_penalty = rate_lt * discount_factor

    cv_st = max(0.0, float(cv_st_dec) - cost_basis_penalty)
    cv_lt = max(0.0, float(cv_lt_dec) - cost_basis_penalty)

    if float(starting_overall) < -IRS_LOSS_DEDUCTION_LIMIT_FLOAT:
        free_room = abs(float(starting_overall)) - IRS_LOSS_DEDUCTION_LIMIT_FLOAT
    else:
        free_room = 0.0

    # Reserve free room for expected future gains (e.g., upcoming withdrawals
    # that will force selling positions at a gain). Don't spend free room on
    # consolidation when it's needed to offset future taxable events.
    # Schedule D nets the actual bank. Future needs affect its opportunity
    # value, never the statutory amount available for netting.
    free_room = max(0.0, free_room)

    # Blended rate over every gain source the optimizer controls: consolidation
    # candidates plus ETF rebal gain lots (both flow through C6 absorption).
    # Rebal lots use the same near-LT pricing as their objective cost term so
    # the absorbed credit matches what the objective charged.
    total_st_gain = sum(float(info.st_gain) for info in symbol_infos.values())
    total_lt_gain = sum(float(info.lt_gain) for info in symbol_infos.values())
    for lot in etf_rebal_lots:
        gain = max(0.0, float(lot.pnl))
        if gain == 0.0:
            continue
        if _effective_gain_rate(lot, rate_st, rate_lt) == rate_lt:
            total_lt_gain += gain
        else:
            total_st_gain += gain
    total_gain = total_st_gain + total_lt_gain
    if total_gain > 0:
        blended_gain_rate = (
            total_st_gain * rate_st + total_lt_gain * rate_lt
        ) / total_gain
    else:
        blended_gain_rate = rate_st

    # Under deemed disposition (no step-up), realizing a gain extinguishes
    # a future tax liability worth rate_lt discounted over the holding
    # horizon — the mirror image of cost_basis_penalty on the harvest side,
    # built from the same discount factor so the two stay symmetric.
    gain_deferral_credit = (
        0.0 if config.step_up_at_death else rate_lt * discount_factor
    )

    return _Rates(
        rate_st=rate_st, rate_lt=rate_lt, cv_st=cv_st, cv_lt=cv_lt,
        free_room=free_room, blended_gain_rate=blended_gain_rate,
        V=float(total_value),
        gain_deferral_credit=gain_deferral_credit,
        cv_st_gross=float(cv_st_dec),
        cv_lt_gross=float(cv_lt_dec),
    )


def filter_rebal_lots(
    etf_all_lots: list[OptLot],
    allocation: dict[str, Decimal],
    target_pct: dict[str, Decimal],
    total_value: Decimal,
) -> list[OptLot]:
    """Filter ETF lots to rebalancing candidates (overweight classes).

    A class is overweight when actual dollars exceed target + 20% relative
    band (Daryanani 2008).
    """
    rebal_lots: list[OptLot] = []
    for lot in etf_all_lots:
        for cls, weight in lot.exposure or ((lot.asset_class, Decimal(1)),):
            actual = float(allocation.get(cls, Decimal("0")))
            target = float(target_pct.get(cls, Decimal("0"))) * float(total_value)
            if weight > 0 and actual > target * (1 + REBAL_DRIFT_BAND):
                rebal_lots.append(lot)
                break
    return rebal_lots


# ---------------------------------------------------------------------------
# Decision reading & result extraction
# ---------------------------------------------------------------------------


def _read_decisions(
    v: _Vars,
    d: ProblemData,
    tol: float = 0.5,
) -> tuple[list[LotAction], list[LotAction], list[LotAction], list[str],
           dict[str, Decimal], dict[str, str], list[LotAction]]:
    """Read binary decisions from solved MIP variables.

    Returns (etf_sells, etf_swaps, stock_harvests, consolidations, buys,
             buy_symbols_result, rebal_sells).

    buys is {asset_class: dollars} aggregated from symbol-level buy vars.
    buy_symbols_result is {asset_class: symbol} — which fund to buy per class.
    """
    etf_sells = _extract_actions(v.sell, d.etf_loss_lots, "sell", tol)
    stock_harvests = _extract_actions(v.harvest, d.stk_loss_lots, "harvest", tol)

    consolidations: list[str] = [
        s for s in d.symbols_list
        if v.consol.value[d.sym_idx[s]] > tol
    ]

    buys: dict[str, Decimal] = {}
    buy_symbols_result: dict[str, str] = {}
    if v.buy is not None:
        # One order per class: the symbol taking the most dollars. C15/C16
        # make a same-class split uneconomic, so this is a tiebreak, not a
        # merge — but if it ever merges, say so.
        largest: dict[str, float] = {}
        for i, (sym, cls) in enumerate(d.buy_symbols_list):
            val = v.buy.value[i]
            if val > 1.0:
                buys[cls] = buys.get(cls, Decimal("0")) + Decimal(str(round(val, 2)))
                if cls in buy_symbols_result:
                    logger.warning(
                        "buy split within %s: %s and %s; preserving separate symbol orders",
                        cls, buy_symbols_result[cls], sym)
                if val > largest.get(cls, 0.0):
                    largest[cls] = val
                    buy_symbols_result[cls] = sym

    rebal_sells = _extract_fractional_actions(v.rebal, d.etf_rebal_lots, "rebal_sell")

    return etf_sells, stock_harvests, consolidations, buys, buy_symbols_result, rebal_sells


def _compute_realized_txn_cost(
    v: _Vars,
    d: ProblemData,
    consolidations: list[str],
) -> float:
    """Compute total transaction cost from realized decisions.

    Must mirror _obj_txn_costs in objective.py — same cost model,
    applied to realized (non-zero) decisions instead of variables.
    """
    cost = 0.0
    for i, lot in enumerate(d.etf_loss_lots):
        if v.sell.value[i] > 0.5:
            cost += _txn_cost(lot.market_value, lot.quantity, d.config)
    for i, lot in enumerate(d.stk_loss_lots):
        if v.harvest.value[i] > 0.5:
            cost += _txn_cost(lot.market_value, lot.quantity, d.config)
    for s in consolidations:
        cost += _consol_txn_cost(d.symbol_infos[s], d.config)
    for i, lot in enumerate(d.etf_rebal_lots):
        frac = float(v.rebal.value[i]) if v.rebal is not None and v.rebal.value is not None else 0.0
        if frac > 0.005:
            # Continuous rebal: cost scales with the fraction sold,
            # mirroring the linear rebal_txn @ v.rebal objective term.
            cost += min(frac, 1.0) * _txn_cost(lot.market_value, lot.quantity, d.config)
    if v.buy is not None:
        cost += _buy_cost_rate(d.config) * float(sum(v.buy.value))
    return cost


def _emitted_tax_totals(
    actions: list[LotAction],
    consolidations: list[str],
    d: ProblemData,
) -> tuple[Decimal, Decimal, Decimal]:
    """Sum gains, losses, and sale proceeds over the EMITTED orders.

    The solver's continuous accounting variables (C5/C6) price the plan at
    exact rebal fractions, but _extract_fractional_actions rounds those
    fractions to whole shares (dropping fractions <= eps, snapping >= 1-eps
    to the whole lot). The plan must report what its orders actually
    realize, so tax totals and proceeds are recomputed here from the
    emitted actions — plus the gain lots of every consolidated symbol,
    which assemble_plan emits whole from SymbolInfo.gaining_lots.
    """
    gains = Decimal("0")
    losses = Decimal("0")
    proceeds = Decimal("0")
    for a in actions:
        proceeds += a.market_value
        if a.pnl > 0:
            gains += a.pnl
        elif a.pnl < 0:
            losses -= a.pnl
    for s in consolidations:
        for lot in d.symbol_infos[s].gaining_lots:
            proceeds += lot.market_value
            if lot.pnl > 0:
                gains += lot.pnl
    cents = Decimal("0.01")
    return gains.quantize(cents), losses.quantize(cents), proceeds.quantize(cents)


def _clamp_buys_to_budget(
    buys: dict[str, Decimal],
    emitted_proceeds: Decimal,
    d: ProblemData,
    costs: Decimal = Decimal(0),
) -> dict[str, Decimal]:
    """Shrink buys so they never exceed cash - reserve + EMITTED proceeds.

    C10 credits rebal proceeds at the continuous solver fraction; emission
    share-rounds, so the orders can raise up to ~half a share's value less
    per fractional rebal lot than the solver budgeted. Trim the (small)
    shortfall from the buys, non-Bonds classes first so the cashflow bond
    floor is never eroded.
    """
    budget_ub = (
        max(Decimal("0"), d.cash_available - Decimal(str(d.config.min_cash_reserve)))
        + emitted_proceeds - costs
    )
    total_buys = sum(buys.values(), Decimal("0"))
    excess = total_buys - budget_ub
    if excess <= 0:
        return buys
    clamped = dict(buys)
    # Bonds last (protect the cashflow bond floor), then largest first.
    for cls in sorted(clamped, key=lambda c: (c == "Bonds", -clamped[c])):
        take = min(excess, clamped[cls])
        clamped[cls] = (clamped[cls] - take).quantize(Decimal("0.01"))
        excess -= take
        if excess <= 0:
            break
    return {cls: dollars for cls, dollars in clamped.items() if dollars > 0}


def _extract_results(
    v: _Vars,
    r: _Rates,
    d: ProblemData,
    problem: cp.Problem,
    cuts: DriftCuts | None = None,
    verification: str = "",
) -> OptimizerResult:
    """Extract structured results from the solved problem."""
    etf_sells, stock_harvests, consolidations, buys, buy_symbols, rebal_sells = (
        _read_decisions(v, d)
    )

    emitted_gains, emitted_losses, emitted_proceeds = _emitted_tax_totals(
        etf_sells + stock_harvests + rebal_sells, consolidations, d,
    )
    txn_cost = _compute_realized_txn_cost(v, d, consolidations)
    buys = _clamp_buys_to_budget(buys, emitted_proceeds, d, Decimal(str(txn_cost)))

    # Tickers the plan opens (C16) net against the ones it closes: the
    # simplification line reports the change in symbol count, priced.
    n_opened = 0
    if v.opens is not None and v.opens.value is not None:
        n_opened = int(np.sum(np.asarray(v.opens.value) > 0.5))

    # Decompose the objective into numbers that mean something:
    #   problem.value = tax_costs + drift_penalty(post-trade) - cash_drag_reward
    #
    #   tax_alpha   = -tax_costs: the economic value of the trades (tax
    #                 savings and PV credits minus transaction and basis
    #                 reset costs), excluding both the tracking-error
    #                 penalty that steered the optimizer and the cash-drag
    #                 tiebreaker (a deploy-idle-cash nudge, not economics).
    #   net_benefit = improvement over doing nothing. The do-nothing plan
    #                 is not free — it carries the drift penalty at the
    #                 CURRENT deviation — so:
    #                 net_benefit = tax_alpha
    #                             + (baseline_drift_penalty - drift_penalty)
    #                 i.e. tax alpha plus the CE value of risk reduced.
    drift_penalty_value = 0.0
    baseline_drift_penalty = 0.0
    if v.drift_dev is not None and v.drift_dev.value is not None:
        drift_penalty_value = _drift_penalty_value(
            np.asarray(v.drift_dev.value), r, d)
        baseline_dev = np.array([
            float(d.allocation.get(c, Decimal("0")))
            - float(d.target_pct.get(c, Decimal("0"))) * r.V
            for c in d.classes
        ])
        baseline_drift_penalty = _drift_penalty_value(baseline_dev, r, d)

    # Net value of the cash-drag term (rate × (buys − proceeds)), added
    # back below so the incentive never colors the reported numbers.
    cash_drag_reward = 0.0
    if v.buy is not None and v.buy.value is not None:
        proceeds_value = float(sell_proceeds_expr(v, d).value)
        cash_drag_reward = CASH_DRAG_RATE * (
            float(np.sum(v.buy.value)) - proceeds_value)

    # The linearized MILP under-states the drift penalty by the final
    # tangent gap (≤ DRIFT_LIN_TOL). Reported numbers use the exact
    # quadratic instead: swap the epigraph term Σt out of the objective
    # value and the exact penalty in.
    objective_value = problem.value
    if cuts is not None and cuts.t.value is not None:
        objective_value = (
            problem.value - float(np.sum(cuts.t.value)) + drift_penalty_value
        )

    tax_alpha = -(objective_value + cash_drag_reward - drift_penalty_value)
    raw_benefit = tax_alpha + (baseline_drift_penalty - drift_penalty_value)

    # Preserve every solved symbol; combining same-class purchases can
    # change exposure and reintroduce a symbol the wash constraints excluded.
    raw_symbol_buys = {sym: Decimal(str(max(0.0, float(v.buy.value[j]))))
                       for j, (sym, _) in enumerate(d.buy_symbols_list)
                       if v.buy is not None and v.buy.value[j] > 1.0}
    class_totals = {cls: sum((raw_symbol_buys.get(sym, Decimal(0))
                             for sym, c in d.buy_symbols_list if c == cls), Decimal(0))
                    for cls in buys}
    symbol_buys = {sym: amount * buys[cls] / class_totals[cls]
                   for sym, cls in d.buy_symbols_list
                   for amount in [raw_symbol_buys.get(sym, Decimal(0))]
                   if amount > 0 and cls in buys and class_totals[cls] > 0}

    # Re-evaluate the executed quantities and budgets. The solver's
    # continuous objective is not an estimate of discarded/rounded orders.
    if d.joint_tax is not None:
        source_lots = {l.idx: l for l in d.etf_loss_lots + d.stk_loss_lots + d.etf_rebal_lots}
        source_lots.update({l.idx: l for info in d.symbol_infos.values() for l in info.gaining_lots})
        fractions = {a.lot_idx: float(a.quantity / source_lots[a.lot_idx].quantity)
                     for a in etf_sells + stock_harvests + rebal_sells}
        for symbol in consolidations:
            fractions.update({l.idx: 1.0 for l in d.symbol_infos[symbol].gaining_lots})
        st = lt = ca = 0.0
        post = {c: float(d.allocation.get(c, 0)) for c in d.classes}
        for idx, fraction in fractions.items():
            lot = source_lots[idx]
            gain = float(lot.pnl) * fraction
            if lot.is_long_term:
                lt += gain
            else:
                st += gain
            ca += d.joint_tax.ca_gain_per_lot[idx] * fraction
            for cls, weight in lot.exposure or ((lot.asset_class, Decimal(1)),):
                post[cls] = post.get(cls, 0) - float(lot.market_value) * fraction * float(weight)
        for symbol, dollars in symbol_buys.items():
            fallback = next(c for sym, c in d.buy_symbols_list if sym == symbol)
            for cls, weight in d.buy_exposures.get(symbol, {fallback: Decimal(1)}).items():
                post[cls] = post.get(cls, 0) + float(dollars) * float(weight)
        # Reported, so priced by the proved engine; the search above used the graph.
        emitted_cost = d.joint_tax.priced(st, lt, ca, d.config)
        simplification = d.simplification_value * (len(consolidations) - n_opened)
        tax_alpha = -emitted_cost - txn_cost + simplification
        actual_dev = np.array([post.get(c, 0) - float(d.target_pct.get(c, 0)) * r.V for c in d.classes])
        actual_drift = _drift_penalty_value(actual_dev, r, d)
        raw_benefit = tax_alpha + baseline_drift_penalty - actual_drift
        objective_value = emitted_cost

    return OptimizerResult(
        symbol_buys=symbol_buys,
        etf_sells=tuple(etf_sells),
        stock_harvests=tuple(stock_harvests),
        consolidations=tuple(consolidations),
        deferred_for_lt=(),
        buys=buys,
        buy_symbols=buy_symbols,
        # Emitted-order totals, NOT v.total_losses/v.total_gains: the
        # solver's C5/C6 values price exact rebal fractions, while the
        # orders are share-rounded — the plan reports what it executes.
        total_losses_harvested=emitted_losses,
        total_gains_realized=emitted_gains,
        net_tax_change=Decimal(str(round(objective_value, 2))),
        transaction_cost=Decimal(str(round(txn_cost, 2))),
        simplification_value=Decimal(str(
            d.simplification_value * (len(consolidations) - n_opened))),
        net_benefit=Decimal(str(round(raw_benefit, 2))),
        tax_alpha=Decimal(str(round(tax_alpha, 2))),
        solver_status=problem.status or "unknown",
        etf_rebal_sells=tuple(rebal_sells),
        verification=verification,
    )


def _lp_resolve(
    v: _Vars,
    objective: cp.Minimize,
    constraints: list,
) -> cp.Problem:
    """Re-solve with integer and binary decisions fixed for dual values.

    Used for testing/diagnostics only (_return_problem=True path).
    """
    discrete = [x for x in cp.Problem(objective, constraints).variables()
                if x.attributes['boolean'] or x.attributes['integer']]
    saved = [(x, x.attributes['boolean'], x.boolean_idx,
              x.attributes['integer'], x.integer_idx) for x in discrete]
    fix_constraints = list(constraints)
    for x in discrete:
        fix_constraints.append(x == np.round(x.value))
        x.attributes['boolean'] = False
        x.boolean_idx = ()
        x.attributes['integer'] = False
        x.integer_idx = ()
    try:
        lp_problem = cp.Problem(objective, fix_constraints)
        if lp_problem.is_qp() and not objective.expr.is_affine():
            lp_problem.solve(solver=cp.CLARABEL, verbose=False, **_CLARABEL_SETTINGS)
        else:
            lp_problem.solve(solver=cp.HIGHS, verbose=False, highs_options={"time_limit": SOLVER_TIMEOUT})
    finally:
        for x, was_bool, was_bool_idx, was_int, was_int_idx in saved:
            x.attributes['boolean'], x.boolean_idx = was_bool, was_bool_idx
            x.attributes['integer'], x.integer_idx = was_int, was_int_idx
    return lp_problem


# ---------------------------------------------------------------------------
# Main entry point
# ---------------------------------------------------------------------------


def build_and_solve(
    data: ProblemData,
    total_value: Decimal,
    starting_overall: Decimal,
    expected_future_gains: Decimal,
    _return_problem: bool = False,
    tax_engine: TaxEngine | None = None,
    expected_income: float = 0.0,
    investment_income: float = 0.0,
) -> "OptimizerResult | tuple[OptimizerResult, cp.Problem]":
    """Build and solve the MIP using cvxpy.

    Variable layout (named, not offset-indexed):
        sell[i]       : binary, sell ETF loss lot i
        harvest[i]    : binary, harvest stock loss lot i
        consol[s]     : binary, consolidate stock symbol s
        buy[c]        : continuous, dollars to buy in asset class c
        total_losses  : continuous, sum of harvested losses
        total_gains   : continuous, sum of realized gains (consolidation + rebal)
        absorbed      : continuous, gains absorbed by free room + new losses
        excess_absorbed : continuous, max(0, absorbed - free_room)

    Objective and constraints are identical to the scipy version — same
    math, algebraic encoding instead of sparse matrix construction.
    """
    d = data

    r = _compute_rates(d.config, tax_engine, expected_income, d.symbol_infos,
                       starting_overall, expected_future_gains, total_value,
                       etf_rebal_lots=d.etf_rebal_lots, investment_income=investment_income)
    v = _create_variables(
        num_etf_lots=len(d.etf_loss_lots),
        num_stk_lots=len(d.stk_loss_lots),
        num_symbols=len(d.symbols_list),
        num_classes=len(d.classes),
        num_buy_symbols=len(d.buy_symbols_list),
        num_rebal=len(d.etf_rebal_lots),
        num_new_symbols=len(d.new_buy_idx),
        force_absorption=absorption_needs_forcing(r, d),
    )

    constraints = _build_constraints(v, r, d)
    joint_term = None
    if d.joint_tax is not None and not d.minimum_turnover:
        from .joint_tax import joint_objective
        joint_term, tax_constraints = joint_objective(v, r, d)
        constraints += tax_constraints

    # SCIP/HiGHS handle the integer paths; a pure QP — continuous rebal
    # fractions against the exact quadratic drift penalty — goes to
    # Clarabel: SCIP's LP backend is numerically unreliable on these
    # (observed returning f=0.12 on a one-variable QP whose optimum is
    # f=0, and hard-failing with "unresolved numerical troubles" on
    # others).
    has_binaries = cp.Problem(cp.Minimize(0), constraints).is_mixed_integer()
    verification = ""
    cuts = None
    if d.minimum_turnover:
        # Minimize trading required by the existing hard constraints. This is
        # a proposal-construction objective, never a household welfare score.
        objective = cp.Minimize(sell_proceeds_expr(v, d) + cp.sum(v.buy))
        problem = cp.Problem(objective, constraints)
        if _scip_solve(problem):
            problem, note = _cross_check(problem)
            verification = 'minimum turnover; ' + note
    elif has_binaries:
        if v.drift_dev is not None:
            cuts = build_drift_cuts(v.drift_dev, r, d)
        if cuts is not None:
            # Drift penalty present: tangent-cut it so the model stays a
            # pure MILP both solvers accept. See drift_linearization.py.
            objective = _build_objective(v, r, d,
                                         drift_terms=[cuts.penalty_term()], joint_term=joint_term)
            problem, constraints, verification = _solve_with_drift_cuts(
                objective, constraints, cuts)
        else:
            objective = _build_objective(v, r, d, drift_terms=[], joint_term=joint_term)
            problem = cp.Problem(objective, constraints)
            if _scip_solve(problem):
                problem, verification = _cross_check(problem)
    else:
        objective = _build_objective(v, r, d, joint_term=joint_term)
        problem = cp.Problem(objective, constraints)
        try:
            problem.solve(solver=cp.CLARABEL, verbose=False, **_CLARABEL_SETTINGS)
        except cp.SolverError:
            pass
        verification = "exact QP (Clarabel)"
        if problem.status not in _OK_STATUSES:
            problem.solve(solver=cp.SCS, verbose=False)
            verification = "exact QP (SCS; Clarabel did not converge)"

    if problem.status not in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE):
        infeasible_result = OptimizerResult(
            etf_sells=(), stock_harvests=(), consolidations=(),
            deferred_for_lt=(), buys={}, buy_symbols={},
            total_losses_harvested=Decimal("0"),
            total_gains_realized=Decimal("0"), net_tax_change=Decimal("0"),
            transaction_cost=Decimal("0"), simplification_value=Decimal("0"),
            net_benefit=Decimal("0"),
            tax_alpha=Decimal("0"),
            solver_status=problem.status or "unknown",
        )
        if _return_problem:
            return infeasible_result, problem
        return infeasible_result

    # LP re-solve for dual values (test-only)
    if _return_problem:
        problem = _lp_resolve(v, objective, constraints)

    result = _extract_results(v, r, d, problem, cuts=cuts,
                              verification=verification)

    if _return_problem:
        return result, problem
    return result
