"""Prepare policy inputs and translate audited native decisions into planner actions."""

import logging
from decimal import Decimal

import numpy as np

from ..config import Config
from ..constants import (
    CASH_DRAG_RATE, EXPECTED_RETURN, IRS_LOSS_DEDUCTION_LIMIT_FLOAT,
    REBAL_DRIFT_BAND,
)
from ..tax_engine import TaxEngine
from ..tax_math import compute_carryforward_rates

from .costs import _buy_cost_rate, _consol_txn_cost, _txn_cost
from .helpers import _extract_actions, _extract_fractional_actions
from .objective import _drift_penalty_value, _effective_gain_rate
from .types import (
    LotAction,
    OptLot,
    OptimizerResult,
    ProblemData,
    SymbolInfo,
    _Rates,
    Decisions,
    search_passed,
)

from .native import invoke, search_request

logger = logging.getLogger(__name__)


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
    v: Decisions,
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
        if v.consol[d.sym_idx[s]] > tol
    ]

    buys: dict[str, Decimal] = {}
    buy_symbols_result: dict[str, str] = {}
    if v.buy is not None:
        # One order per class: the symbol taking the most dollars. C15/C16
        # make a same-class split uneconomic, so this is a tiebreak, not a
        # merge — but if it ever merges, say so.
        largest: dict[str, float] = {}
        for i, (sym, cls) in enumerate(d.buy_symbols_list):
            val = v.buy[i]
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
    v: Decisions,
    d: ProblemData,
    consolidations: list[str],
) -> float:
    """Compute total transaction cost from realized decisions.

    Rounded orders subsequently receive their actual grouped commissions.
    """
    cost = 0.0
    for i, lot in enumerate(d.etf_loss_lots):
        if v.sell[i] > 0.5:
            cost += _txn_cost(lot.market_value, lot.quantity, d.config)
    for i, lot in enumerate(d.stk_loss_lots):
        if v.harvest[i] > 0.5:
            cost += _txn_cost(lot.market_value, lot.quantity, d.config)
    for s in consolidations:
        cost += _consol_txn_cost(d.symbol_infos[s], d.config)
    for i, lot in enumerate(d.etf_rebal_lots):
        frac = float(v.rebal[i]) if v.rebal else 0.0
        if frac > 0.005:
            # Continuous rebal: cost scales with the fraction sold,
            # mirroring the linear rebal_txn @ v.rebal objective term.
            cost += min(frac, 1.0) * _txn_cost(lot.market_value, lot.quantity, d.config)
    if v.buy is not None:
        cost += _buy_cost_rate(d.config) * float(sum(v.buy))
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
    v: Decisions,
    r: _Rates,
    d: ProblemData,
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
    if v.opens:
        n_opened = int(np.sum(np.asarray(v.opens) > 0.5))

    # Decompose the objective into numbers that mean something:
    #   v.cost = tax_costs + drift_penalty(post-trade) - cash_drag_reward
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
    if v.drift_dev:
        drift_penalty_value = _drift_penalty_value(
            np.asarray(v.drift_dev), r, d)
        baseline_dev = np.array([
            float(d.allocation.get(c, Decimal("0")))
            - float(d.target_pct.get(c, Decimal("0"))) * r.V
            for c in d.classes
        ])
        baseline_drift_penalty = _drift_penalty_value(baseline_dev, r, d)

    # Net value of the cash-drag term (rate × (buys − proceeds)), added
    # back below so the incentive never colors the reported numbers.
    cash_drag_reward = 0.0
    if v.buy:
        proceeds_value = v.proceeds
        cash_drag_reward = CASH_DRAG_RATE * (
            float(np.sum(v.buy)) - proceeds_value)

    # Rust replaces tangent prices with the exact class-risk cost at the incumbent.
    objective_value = v.cost
    tax_alpha = -(objective_value + cash_drag_reward - drift_penalty_value)
    raw_benefit = tax_alpha + (baseline_drift_penalty - drift_penalty_value)

    # Preserve every solved symbol; combining same-class purchases can
    # change exposure and reintroduce a symbol the wash constraints excluded.
    raw_symbol_buys = {sym: Decimal(str(max(0.0, float(v.buy[j]))))
                       for j, (sym, _) in enumerate(d.buy_symbols_list)
                       if v.buy is not None and v.buy[j] > 1.0}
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
        solver_status=v.status,
        etf_rebal_sells=tuple(rebal_sells),
        verification=verification, diagnostics=v.diagnostics,
    )


def build_and_solve(
    data: ProblemData,
    total_value: Decimal,
    starting_overall: Decimal,
    expected_future_gains: Decimal,
    tax_engine: TaxEngine | None = None,
    expected_income: float = 0.0,
    investment_income: float = 0.0,
) -> OptimizerResult:
    """Ask the native optimizer for an audited lot proposal."""
    d = data

    r = _compute_rates(d.config, tax_engine, expected_income, d.symbol_infos,
                       starting_overall, expected_future_gains, total_value,
                       etf_rebal_lots=d.etf_rebal_lots, investment_income=investment_income)

    try:
        v = Decisions(**invoke('search', search_request(d, r)))
    except ValueError as error:
        if not str(error).startswith('Native search failed. infeasible'):
            raise
        return OptimizerResult((), (), (), (), {}, {}, *(Decimal(0) for _ in range(7)),
                               solver_status='infeasible', verification=str(error))
    audit = v.diagnostics
    gap = audit['gap_usd']
    verified = search_passed(v.status, audit)
    note = 'verified' if verified else 'unverified'
    amount = f"${gap:.4f}" if gap is not None else "unavailable"
    note += f" search (HiGHS and SCIP), objective gap {amount}"
    if not verified:
        note += ". " + ', '.join(audit['checks'])
    if d.minimum_turnover:
        note = 'minimum turnover, ' + note
    return _extract_results(v, r, d, verification=note)
