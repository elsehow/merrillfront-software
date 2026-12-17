"""Transport planner data to the Rust model, integer fitter and order review."""
from dataclasses import asdict
from decimal import Decimal
import json
import math
import os
from pathlib import Path
import subprocess


def binary_path():
    path = os.environ.get('MERRILLFRONT_REBALANCE_BIN')
    if path:
        return Path(path)
    from ..merrillfront_tax import binary_path as tax_binary
    return tax_binary().with_name('finplan-rebalance')


def binaries():
    rust = binary_path()
    return rust, Path(os.environ.get('MERRILLFRONT_SOLVER_BIN', rust.with_name('mf-milp')))


def invoke(operation, request):
    payload = json.dumps(dict(operation=operation, request=request), allow_nan=False,
                         default=lambda x: str(x) if isinstance(x, Decimal) else _unsupported(x))
    result = subprocess.run([binary_path()], input=payload, text=True, capture_output=True)
    if result.returncode:
        raise ValueError(f'Native {operation} failed. {result.stderr.strip()}')
    return json.loads(result.stdout)


def export_order_terms(portfolio, **terms):
    """Use explicit USD evidence for staged order pricing and funding."""
    return invoke('export_order_terms', dict(
        reported_usd=dict(portfolio.cash.balances).get('USD'),
        settled_usd=dict(portfolio.cash.settled_balances).get('USD'),
        **terms,
    ))


def _unsupported(x):
    raise TypeError(type(x).__name__)


def weights(values):
    return {c: float(w) for c, w in values.items()}


def company_request(model, config):
    if model is None:
        return None
    from .composition import company_risk_coeff
    before = model['before']
    u = model.get('uncertainty')
    return dict(band=float(model['band_usd']), wealth=float(before['portfolio_usd']),
                before={k: float(v['drift_usd']) for k, v in before['companies'].items()},
                exposures={s: weights(w) for s, w in model['exposures'].items()},
                risk=company_risk_coeff(model, config),
                uncertainty=None if u is None else dict(
                    actual=float(u['actual_usd']), target=float(u['target_usd']),
                    maximum=float(u['maximum_usd']), weights=weights(u['instrument_weights'])))


def _factors(d, r):
    import numpy as np
    from .objective import _drift_sigma, _drift_penalty_coeff, _LEGACY_GAMMA_TILDE

    cov = _drift_sigma(d)
    if cov is None:
        gamma = _LEGACY_GAMMA_TILDE / r.V if r.V > 0 else 1.
        return (np.eye(len(d.classes)) * np.sqrt(gamma)).tolist()
    values, vectors = np.linalg.eigh(cov)
    return (np.diag(np.sqrt(np.maximum(values, 0.) * _drift_penalty_coeff(r, d))) @ vectors.T).tolist()


def search_request(d, r):
    from ..constants import CASH_DRAG_RATE, PROOF_TIMEOUT
    from ..merrillfront_tax import policies, _wire
    from .costs import estimate_costs, unitemized_order

    config, joint = d.config, d.joint_tax
    if not d.required_exits.issubset(d.sym_idx):
        raise ValueError('Required exit is not an eligible consolidation candidate')
    consolidations = [d.symbol_infos[symbol] for symbol in d.symbols_list]
    sale_lots = (*d.etf_loss_lots, *d.stk_loss_lots, *d.etf_rebal_lots,
                 *(lot for info in consolidations for lot in info.gaining_lots))
    fees = estimate_costs(
        config, lots=[(lot.market_value, lot.quantity, 1) for lot in sale_lots],
        unitemized=map(unitemized_order, consolidations),
    )
    lot_costs = dict(zip(((lot.market_value, lot.quantity) for lot in sale_lots),
                         fees['lot_costs'], strict=True))

    def lot(l):
        return dict(idx=l.idx, symbol=l.symbol, mv=float(l.market_value), pnl=float(l.pnl),
                    long=l.is_long_term, restricted=l.wash_restricted,
                    exposure=weights(dict(l.exposure or ((l.asset_class, 1),))),
                    ca=float(joint.ca_gain_per_lot[l.idx]) if joint else 0.,
                    fee=float(lot_costs[l.market_value, l.quantity]))

    def consolidation(info, fee):
        if info.total_gain and not info.gaining_lots and (joint or d.source_quantities):
            raise ValueError('Executable consolidations require individual gain lots')
        return dict(losses=list(info.losing_lot_indices), lots=list(map(lot, info.gaining_lots)),
                    required=info.symbol in d.required_exits, short=float(info.st_gain),
                    long=float(info.lt_gain), unitemized_fees=float(fee))

    forward = d.target_pct if d.target_forward_pct is None else d.target_forward_pct
    return dict(
        etf=list(map(lot, d.etf_loss_lots)), stock=list(map(lot, d.stk_loss_lots)),
        trims=list(map(lot, d.etf_rebal_lots)),
        consolidations=[consolidation(info, fee)
                        for info, fee in zip(consolidations, fees['unitemized_costs'], strict=True)],
        buys=[dict(symbol=s, exposure=weights(d.buy_exposures.get(s, {c: 1})), new=i in d.new_buy_idx)
              for i, (s, c) in enumerate(d.buy_symbols_list)],
        classes=[dict(name=c, held=float(d.allocation.get(c, 0)), target=float(d.target_pct.get(c, 0)),
                      forward=float(forward.get(c, 0)), anchor=None if d.allocation_anchor is None
                      else float(d.allocation_anchor.get(c, 0))) for c in d.classes],
        sources={i: [s, float(q)] for i, (s, q) in d.source_quantities.items()},
        wealth=r.V, cash=max(0., float(d.cash_available - config.min_cash_reserve)),
        band=float(d.drift_band), floor=float(d.cashflow_bond_floor),
        simplification=float(d.simplification_value), cash_drag=CASH_DRAG_RATE,
        minimum_fee=float(config.min_commission), buy_rate=float(fees['buy_rate']),
        buffer=float(config.buy_limit_buffer),
        realization_range_usd=None if d.realization_range_usd is None else list(map(float, d.realization_range_usd)),
        equity_range=None if d.equity_range is None else list(map(float, d.equity_range)),
        blocked_sales=sorted(d.blocked_sales), rates=asdict(r), seconds=PROOF_TIMEOUT,
        factors=_factors(d, r), company=company_request(d.composition_model['model'], config)
        if d.composition_model else None,
        joint=None if joint is None else dict(
            annual=_wire(dict(operation='annual', **policies(joint.profile))),
            valuation=_wire(dict(operation='valuation', **joint.valuation_terms(r.rate_lt, config))),
            inputs=joint.inputs(0., 0., 0.)))


def reprice_closing_objective(plan, orders, model):
    """Price the fitted quantities on the search objective at their marks."""
    result = dict(scope='eligible_lots_at_marks', valuation='search_model_at_marks', lower_bound_usd=None,
                  economic_cost_usd=None, gap_usd=None, status='unavailable')
    if model is None:
        source = (plan.diagnostics or {}).get('source_search') or {}
        if restrictions := source.get('closing_objective', {}).get('restrictions'):
            result['restrictions'] = restrictions
        return dict(result, reason='The original search model is unavailable for this basket')
    result['restrictions'] = model['restrictions']
    consolidation_indices = model['consolidation_indices']
    sell_shares = {}
    consolidations = set()
    for sale in plan.sells:
        sell_shares[sale.lot_idx] = sell_shares.get(sale.lot_idx, Decimal(0)) + Decimal(str(sale.quantity))
        if sale.action == 'consolidate':
            if sale.symbol not in consolidation_indices:
                return dict(result, reason=f'Consolidation of {sale.symbol} was outside the search menu')
            consolidations.add(consolidation_indices[sale.symbol])
    buy_dollars = {}
    ratios = {}
    for order in orders:
        buy_dollars[order.symbol] = buy_dollars.get(order.symbol, Decimal(0)) + order.price * order.shares
        ratio = float(order.limit_price / order.price)
        ratios[order.symbol] = min(ratios.get(order.symbol, ratio), ratio)
    fixed = dict(sell_shares={i: float(q) for i, q in sell_shares.items()},
                 buy_dollars=weights(buy_dollars), consolidations=sorted(consolidations),
                 limit_ratios=ratios)
    ratio_key = tuple(sorted(ratios.items()))
    bounds = model['eligible_bounds']
    cached_bound = bounds.get(ratio_key)

    try:
        priced = invoke('search', dict(model['request'], fixed=fixed,
                                      skip_eligible_bound=cached_bound is not None))['diagnostics']
    except ValueError as error:
        message = str(error).removeprefix('Native search failed. ')
        if message.startswith('infeasible model'):
            message = 'Fitted quantities violate the eligible model constraints at marks'
        return dict(result, reason=message)
    if priced.get('coverage') != 'fixed_basket' or priced.get('checks') != ['verified']:
        return dict(result, reason='The fixed-basket objective did not pass the native audit')
    cost = priced['economic_cost_usd']
    result.update(economic_cost_usd=cost, components_usd=priced['components_usd'],
                  approximation_usd=priced['approximation_usd'])
    lower_bound = cached_bound if cached_bound is not None else priced.get('eligible_lower_bound')
    if lower_bound is None or not math.isfinite(lower_bound):
        return dict(result, reason='The eligible model at marks has no lower bound')
    if cost < lower_bound - 0.0001:
        return dict(result, reason='The fixed-basket cost falls below the eligible lower bound')
    bounds[ratio_key] = lower_bound
    return dict(result, status='priced', lower_bound_usd=lower_bound, gap_usd=max(0., cost - lower_bound))
