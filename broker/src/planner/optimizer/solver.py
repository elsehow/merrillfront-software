"""Prepare policy inputs and translate audited native decisions into planner actions."""

import logging
from decimal import Decimal

import numpy as np

from ..config import Config
from ..constants import (
    EXPECTED_RETURN, IRS_LOSS_DEDUCTION_LIMIT_FLOAT,
)
from ..merrillfront_tax import _wire
from ..tax_engine import TaxEngine
from ..tax_math import compute_carryforward_rates

from .costs import unitemized_order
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

from .menu import overweight_lots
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
    closing = {lot.idx for info in symbol_infos.values() for lot in info.gaining_lots}
    for lot in etf_rebal_lots:
        if lot.idx in closing:
            continue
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
    band (Daryanani 2008). Rust decides; this only sends the facts.
    """
    exposures = [lot.exposure or ((lot.asset_class, Decimal(1)),) for lot in etf_all_lots]
    names = {cls for exposure in exposures for cls, _ in exposure} | set(allocation) | set(target_pct)
    classes = {cls: (float(allocation.get(cls, Decimal("0"))), float(target_pct.get(cls, Decimal("0"))))
               for cls in names}
    # Positions, not lot.idx, name the lots: fixtures may repeat an idx.
    kept = set(overweight_lots(list(enumerate(exposures)), classes, float(total_value)))
    return [lot for i, lot in enumerate(etf_all_lots) if i in kept]


# ---------------------------------------------------------------------------
# Decision reading & result extraction
# ---------------------------------------------------------------------------


def _propose_continuous(v: Decisions, d: ProblemData) -> dict:
    def lot_request(lot: OptLot) -> dict:
        return dict(lot_idx=lot.idx, symbol=lot.symbol, market_value=lot.market_value,
                    pnl=lot.pnl, quantity=lot.quantity)

    def lot_decisions(lots, decisions):
        return [dict(lot=lot_request(lot), selected=selected)
                for lot, selected in zip(lots, decisions, strict=True)]

    return invoke('propose_continuous', _wire(dict(
        etf=lot_decisions(d.etf_loss_lots, v.sell),
        stock=lot_decisions(d.stk_loss_lots, v.harvest),
        trims=lot_decisions(d.etf_rebal_lots, v.rebal) if v.rebal is not None else [],
        consolidations=[dict(symbol=symbol, selected=v.consol[d.sym_idx[symbol]],
                             gains=[lot_request(lot) for lot in d.symbol_infos[symbol].gaining_lots],
                             unitemized=unitemized_order(d.symbol_infos[symbol]))
                        for symbol in d.symbols_list],
        buys=[{'symbol': symbol, 'class': cls, 'amount': amount}
              for (symbol, cls), amount in zip(d.buy_symbols_list, v.buy, strict=True)]
        if v.buy is not None else [],
        opens=v.opens or [],
        cash=d.cash_available,
        min_reserve=d.config.min_cash_reserve,
        fees=v.diagnostics.get('components_usd', {}).get('fees'),
        schedule=dict(minimum=d.config.min_commission, per_share=d.config.commission_per_share,
                      spread_rate=d.config.estimated_spread_pct),
    )))


def _extract_results(
    v: Decisions,
    r: _Rates,
    d: ProblemData,
    verification: str = "",
) -> OptimizerResult:
    """Extract structured results from the solved problem."""
    proposal = _propose_continuous(v, d)

    def actions(field, action):
        return tuple(LotAction(
            lot_idx=lot['lot_idx'], symbol=lot['symbol'], action=action,
            market_value=Decimal(lot['market_value']), pnl=Decimal(lot['pnl']),
            quantity=Decimal(lot['quantity']),
        ) for lot in proposal[field])

    etf_sells = actions('etf_sells', 'sell')
    stock_harvests = actions('stock_harvests', 'harvest')
    rebal_sells = actions('etf_rebal_sells', 'rebal_sell')
    consolidations = tuple(proposal['consolidations'])
    buys = {cls: Decimal(dollars) for cls, dollars in proposal['buys']}
    buy_symbols = dict(proposal['buy_symbols'])
    symbol_buys = {symbol: Decimal(dollars) for symbol, dollars in proposal['symbol_buys']}
    for cls, first, second in proposal['buy_splits']:
        logger.warning(
            "buy split within %s: %s and %s; preserving separate symbol orders",
            cls, first, second)
    txn_cost = float(proposal['unrounded_fees'])
    n_opened = proposal['opened']

    # Report the native components separately. Tracking risk and the
    # position preference are never changes in the tax bill.
    components = v.diagnostics.get('components_usd', {})
    tax_cost = components.get('tax_and_deferral', v.cost)
    tax_alpha = -tax_cost - components.get('fees', 0.)
    position_value = -components.get('positions', 0.)
    drift_penalty_value = components.get('allocation_risk', 0.)
    baseline_drift_penalty = 0.0
    if v.drift_dev:
        baseline_dev = np.array([
            float(d.allocation.get(c, Decimal("0")))
            - float(d.target_pct.get(c, Decimal("0"))) * r.V
            for c in d.classes
        ])
        baseline_drift_penalty = _drift_penalty_value(baseline_dev, r, d)

    # This display compares tax, trading costs, position preference and
    # class risk. The search receipt retains the full six-term objective.
    raw_benefit = tax_alpha + position_value + baseline_drift_penalty - drift_penalty_value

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
        tax_alpha = -emitted_cost - txn_cost
        actual_dev = np.array([post.get(c, 0) - float(d.target_pct.get(c, 0)) * r.V for c in d.classes])
        actual_drift = _drift_penalty_value(actual_dev, r, d)
        raw_benefit = tax_alpha + simplification + baseline_drift_penalty - actual_drift
        tax_cost = emitted_cost

    return OptimizerResult(
        symbol_buys=symbol_buys,
        etf_sells=etf_sells,
        stock_harvests=stock_harvests,
        consolidations=consolidations,
        deferred_for_lt=(),
        buys=buys,
        buy_symbols=buy_symbols,
        # Emitted-order totals, NOT v.total_losses/v.total_gains: the
        # solver's C5/C6 values price exact rebal fractions, while the
        # orders are share-rounded — the plan reports what it executes.
        total_losses_harvested=Decimal(proposal['losses']),
        total_gains_realized=Decimal(proposal['gains']),
        net_tax_change=Decimal(str(round(tax_cost, 2))),
        transaction_cost=Decimal(proposal['fees']),
        simplification_value=Decimal(str(
            d.simplification_value * (len(consolidations) - n_opened))),
        net_benefit=Decimal(str(round(raw_benefit, 2))),
        tax_alpha=Decimal(str(round(tax_alpha, 2))),
        solver_status=v.status,
        etf_rebal_sells=rebal_sells,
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
    *,
    search_context: dict | None = None,
) -> OptimizerResult:
    """Ask the native optimizer for an audited lot proposal."""
    d = data

    r = _compute_rates(d.config, tax_engine, expected_income, d.symbol_infos,
                       starting_overall, expected_future_gains, total_value,
                       etf_rebal_lots=d.etf_rebal_lots, investment_income=investment_income)

    request = search_request(d, r)
    try:
        v = Decisions(**invoke('search', request))
    except ValueError as error:
        if not str(error).startswith('Native search failed. infeasible'):
            raise
        return OptimizerResult((), (), (), (), {}, {}, *(Decimal(0) for _ in range(7)),
                               solver_status='infeasible', verification=str(error))
    if search_context is not None:
        search_context['closing_search'] = dict(request=request, consolidation_indices=d.sym_idx,
                                                eligible_bounds={})
    audit = v.diagnostics
    gap = audit['gap_usd']
    verified = search_passed(v.status, audit)
    note = 'verified' if verified else 'unverified'
    amount = f"${gap:.4f}" if gap is not None else "unavailable"
    note += f" search (HiGHS), objective gap {amount}"
    if not verified:
        note += ". " + ', '.join(audit['checks'])
    return _extract_results(v, r, d, verification=note)
