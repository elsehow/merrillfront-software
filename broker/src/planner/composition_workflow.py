"""Offline composition workflow around the rebalancing rule and the order review.

Inputs include explicit marked lots, policy and frozen buy quotes. No source or
quote refresh, broker connection or trade-execution authority.
"""
from dataclasses import dataclass
from datetime import date
from decimal import Decimal

from . import rule
from .composition import marked_holdings
from .merrillfront_trades import module
from .optimizer.trade_plan import BuyAction, TradePlan
from .optimizer.types import BuyOrder
from .optimizer.composition import validate_review
from .orders import finalize_buy_orders


@dataclass(frozen=True)
class CompositionProposal:
    readiness: dict
    plan: TradePlan
    orders: tuple[BuyOrder, ...]
    intended_buys: tuple[BuyAction, ...]


def readiness(inputs, *, allow_identifier_matching=False):
    """Shared readiness report. Exact-identifier matching without an issuer
    registry is accepted only when the caller opts in explicitly."""
    policy = inputs.composition_policy
    if policy is None:
        raise ValueError('Explicit composition policy required')
    if policy.analysis_scenario is not None:
        raise ValueError('Conditional approximation is offline analysis, not verified workflow readiness')
    if policy.identity_basis != 'security_master_v1' and not (
            allow_identifier_matching and policy.identity_basis == 'identifiers_only_v1'):
        raise ValueError('Dated security-to-company registry required for this workflow')
    module('composition')
    from tools.trades.composition_readiness import inspect
    portfolio = dict(holdings=marked_holdings([inputs.portfolio],policy.security_classes)+list(policy.additional_holdings),
        direct_rows=policy.direct_rows,allocation=policy.allocation,target_fund=policy.target_fund,target_basis=policy.target_basis)
    # Include all declared instruments, even candidates not currently held.
    candidates=[dict(symbol=s,asset_class=c) for s,c in policy.security_classes.items() if c!='Cash']
    return inspect(policy.bundle,portfolio,master=policy.security_master,binary=policy.binary,today=policy.today,
        candidates=candidates,max_company_drift_weight=policy.max_company_drift_weight,
        max_unidentified_weight=policy.max_unidentified_weight,
        economic_reviews=policy.economic_reviews,economic_authorities=policy.economic_authorities,
        economic_evidence_root=policy.economic_evidence_root,economic_max_age_days=policy.economic_max_age_days,
        max_ignored_fund_weight=policy.max_ignored_fund_weight,identity_basis=policy.identity_basis,
        unsourced_as_unidentified=policy.unsourced_as_unidentified)


def propose(inputs, *, prices, quote_dates, allow_identifier_matching=False):
    """Readiness, the rule's basket and the order review of its whole-share orders."""
    report=readiness(inputs,allow_identifier_matching=allow_identifier_matching)
    if not report['optimizer_inputs_ready']:
        raise ValueError('Composition inputs blocked: '+', '.join(b['code'] for b in report['blockers']))
    policy=inputs.composition_policy
    # Refuse implicit network fallback: both funds the rule may buy need an
    # explicit, dated, fresh quote before the rule runs.
    marks,stamps={},{}
    for symbol in rule.funds(inputs):
        value=prices.get(symbol)
        if not isinstance(value,Decimal) or not value.is_finite() or value<=0:
            raise ValueError('Explicit finite frozen buy quote required: '+symbol)
        stamp=quote_dates.get(symbol)
        try:
            day=date.fromisoformat(stamp) if isinstance(stamp,str) else stamp
            age=(policy.today-day).days
        except (TypeError,ValueError):
            raise ValueError('Explicit frozen quote date required: '+symbol) from None
        if not 0<=age<=inputs.config.max_data_staleness_days:
            raise ValueError('Frozen quote is stale or future-dated: '+symbol)
        marks[symbol],stamps[symbol]=value,stamp
    plan,orders=rule.propose(inputs,marks,stamps)
    finalized=finalize_buy_orders(plan,inputs.portfolio,orders,inputs.config,inputs.mapping,inputs.target_allocation,
        frozen_marks={order.symbol:order.price for order in orders})
    validate_review(finalized,inputs.portfolio,orders,policy=policy)
    return CompositionProposal(report, finalized, tuple(orders), tuple(plan.buys))
