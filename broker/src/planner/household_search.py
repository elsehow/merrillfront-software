"""Feasible exact-lot proposals for native household ranking. No welfare formula."""
from dataclasses import replace
import math

from .optimizer import compute_optimal_actions
from .optimizer.classify import partition_symbols_by_lt
from .optimizer.errors import OptimizerError
from .optimizer.joint_tax import assess_joint_plan
from .optimizer.stages import classify
from .views import compute_buy_orders, finalize_buy_orders


def turnover(plan):
    return sum(s.market_value for s in plan.sells) + sum(b.dollars for b in plan.buys)


def build_candidates(inputs, *, baseline=None, baseline_only=False):
    """Finite declared proposals; solver optimality is not global welfare optimality."""
    plans, orders, excluded = {}, {}, []

    def finalize(label, candidate_inputs):
        plan = compute_optimal_actions(candidate_inputs)
        from .optimizer.types import search_passed
        if not search_passed(plan.solver_status, getattr(plan, "diagnostics", None)):
            raise ValueError('Candidate solve did not establish feasibility and optimality')
        buys = compute_buy_orders(plan, inputs.portfolio, inputs.config)
        plan = finalize_buy_orders(plan, inputs.portfolio, buys, inputs.config,
                                   inputs.mapping, inputs.target_allocation)
        if inputs.joint_tax is not None:
            plan = replace(plan, tax_scenarios=assess_joint_plan(
                inputs.joint_tax, plan, inputs.portfolio, inputs.config))
        cash = plan.post_trade_allocation.get('Cash', 0)
        if cash + .01 < min(float(inputs.config.min_cash_reserve), float(inputs.portfolio.cash.amount)):
            raise ValueError('Candidate breaches cash minimum')
        plans[label], orders[label] = plan, buys
        return plan

    classification = classify(inputs.portfolio, inputs.mapping, inputs.equivalents)
    eligible, _ = partition_symbols_by_lt(dict(classification.symbol_infos))
    # Preserve the existing tax-aware basket as one challenger. Its allocation
    # supplies the already-configured exposure mandate, not selection authority.
    if baseline is None:
        reference = finalize('reference', replace(
            inputs, allocation_only=False, allocation_anchor=None,
            simplification_value=0, required_exits=frozenset()))
    else:
        reference, baseline_orders = baseline
        from .optimizer.types import search_passed
        if not search_passed(reference.solver_status, getattr(reference, "diagnostics", None)):
            raise ValueError('The tax-aware baseline must be optimal')
        plans['reference'], orders['reference'] = reference, baseline_orders
    anchor = {c: v for c, v in reference.post_trade_allocation.items() if c != 'Cash'}
    finalize('baseline', replace(inputs, minimum_turnover=True, allocation_only=False,
        allocation_anchor=anchor, simplification_value=0, required_exits=frozenset()))
    from .merrillfront_trades import module
    groups = [] if baseline_only else module('proposals').schedule([
        dict(symbol=s, value_usd=float(info.total_mv)) for s, info in eligible.items()])
    signatures = set()
    for label, allocation_only, symbols in groups:
        signature = (allocation_only, tuple(sorted(symbols)))
        if signature in signatures or (not allocation_only and not symbols):
            continue
        signatures.add(signature)
        try:
            plan = finalize(label, replace(
                inputs, allocation_only=allocation_only, simplification_value=0,
                allocation_anchor=anchor, required_exits=frozenset(symbols)))
            for cls, value in anchor.items():
                actual = plan.post_trade_allocation.get(cls, 0)
                if not math.isfinite(actual) or abs(actual-value) > plan.allocation_tolerance.get(cls, 0)+.02:
                    raise ValueError('Executed allocation differs from the reference')
        except (OptimizerError, ValueError) as error:
            plans.pop(label, None)
            orders.pop(label, None)
            excluded.append(dict(id=label, reason=str(error)))
    return plans, orders, dict(
        method='bounded exact-lot proposals; native household ranking',
        allocation_anchor=anchor, reference_kind='tax_aware', baseline_id='baseline',
        baseline_kind='minimum_turnover',
        baseline_scope='Minimum turnover within classified tradable lots and available buy funds; finalized whole-share orders are independently validated.',
        configured_cash_minimum_usd=float(inputs.config.min_cash_reserve),
        candidates=[dict(id=k, turnover_usd=turnover(p), fees_usd=p.transaction_cost,
                         losses_harvested_usd=p.total_losses_harvested)
                    for k, p in plans.items()], excluded=excluded)


def make_mandate(inputs, plans):
    """Expose existing execution requirements and instrument facts verbatim."""
    reference = plans['reference']
    symbols = {lot.symbol for lot in inputs.portfolio.lots}
    symbols.update(b.symbol for plan in plans.values() for b in plan.buys)
    from . import clock
    from .wash import build_recent_buys, is_wash_restricted, symbols_with_recent_loss_sales
    recent = build_recent_buys(inputs.portfolio.lots)
    restricted = [i for i, lot in enumerate(inputs.portfolio.lots)
                  if lot.unrealized_pnl < 0 and is_wash_restricted(lot.symbol, inputs.equivalents, recent, clock.today())]
    return dict(cash_minimum_usd=float(inputs.config.min_cash_reserve),
        bond_floor_usd=reference.cashflow_bond_floor,
        restricted_loss_lots=restricted,
        blocked_buy_symbols=sorted(symbols_with_recent_loss_sales(inputs.portfolio.realized_trades, clock.today())),
        symbol_exposures={s:{k:float(v) for k,v in inputs.mapping.get_exposure(s).items()} for s in sorted(symbols)},
        allocation_anchor={k:v for k,v in reference.post_trade_allocation.items() if k != 'Cash'},
        allocation_tolerances={k:p.allocation_tolerance for k,p in plans.items()})


def add_lot_neighbors(inputs, plans, orders, proposals, request, source_id='baseline', *, refine=False, limit=4, mandate=None):
    """Materialize shared proposals through existing broker execution checks."""
    from .merrillfront_trades import module
    from .optimizer.trade_plan import SellAction
    mandate = make_mandate(inputs, plans) if mandate is None else mandate
    candidates = module('proposals').lot_neighbors(
        request, source_id, mandate['restricted_loss_lots'], refine=refine, limit=limit)
    added = False
    source = plans[source_id]
    from .optimizer.verify import check_receipt_binding
    check_receipt_binding(source, inputs.portfolio, orders[source_id])
    context = dict(source.verification_context, joint_tax=inputs.joint_tax, equivalents=inputs.equivalents)
    for candidate in candidates:
        label = candidate['id']
        try:
            sales = []
            for sale in candidate['sales']:
                i, fraction = sale['lot'], sale['fraction']
                lot = inputs.portfolio.lots[i]
                exposure = tuple(inputs.mapping.get_exposure(lot.symbol).items())
                asset_class = max(exposure, key=lambda x: x[1])[0]
                sales.append(SellAction(lot.symbol, asset_class,
                    float(lot.market_value)*fraction, float(lot.unrealized_pnl)*fraction,
                    i, 'rebal_sell', float(lot.quantity)*fraction, exposure, lot.lot_id))
            plan = replace(source, sells=tuple(sales), net_benefit=0, tax_alpha=0,
                total_losses_harvested=sum(-s.pnl for s in sales if s.pnl<0),
                total_gains_realized=sum(s.pnl for s in sales if s.pnl>0),
                verification_context=context, verification_receipt={}, tax_scenarios={},
                verification='Lot substitution. Search bound applies only to its source basket.',
                diagnostics=dict(source_search=source.diagnostics, source_status=source.solver_status),
                solver_status='substitution')
            plan = finalize_buy_orders(plan, inputs.portfolio, orders[source_id], inputs.config,
                                       inputs.mapping, inputs.target_allocation)
            if inputs.joint_tax is not None:
                plan = replace(plan, tax_scenarios=assess_joint_plan(
                    inputs.joint_tax, plan, inputs.portfolio, inputs.config))
            # These old proposal proxies do not measure the native objective.
            plan = replace(plan, net_benefit=0, tax_alpha=0)
            plans[label], orders[label] = plan, orders[source_id]
            proposals['candidates'].append(dict(id=label, turnover_usd=turnover(plan),
                fees_usd=plan.transaction_cost, losses_harvested_usd=plan.total_losses_harvested))
            added = True
        except (OptimizerError, ValueError) as error:
            proposals['excluded'].append(dict(id=label, reason=str(error)))
    return added
