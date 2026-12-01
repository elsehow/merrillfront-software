"""Read the single shared publication into exact broker review/export objects."""
from __future__ import annotations
from dataclasses import replace
from decimal import Decimal
import json

from src.planner import joint_store, plan_allocation
from src.planner.merrillfront_trades import module
from src.planner.plan_review import review_plan
from src.planner.exposure import calculate_exposure
from web import state


def current(s: state.PortfolioState, name: str, target: dict[str,Decimal]) -> state.OptResult | None:
    if state.CONFIG.default_allocation!='merrillfront' or state.CONFIG.facts is None:
        return None
    plan_path=state.CONFIG.facts.plan_path
    shared=module('allocation');publisher=module('recommendation')
    snapshot=plan_allocation.snapshot(s.portfolio,state.CONFIG,state.MAPPING)
    context=shared.context(plan_path,snapshot)
    selected=publisher.selection(plan_path,context)
    record=publisher.current(plan_path,context,selected)
    if record is None: return None
    if (name!='merrillfront:'+record['target']['allocation_id']
            or {k:float(v) for k,v in target.items()}!=record['target']['weights']):
        raise ValueError('The broker requested a different allocation from the published recommendation')
    inputs=state._optimizer_inputs(s,target)
    plan,orders,broker_review=joint_store.review(plan_path,record['proposal_id'],record['candidate']['id'],
        inputs,snapshot,record['selection_id'],s.csv_mtimes)
    # The HTTP receipt uses Flask's Decimal-as-float encoding; exact Decimals are
    # independently bound in the retained artifact and restored orders.
    plain=json.loads(json.dumps(broker_review,default=float,allow_nan=False))
    if plain!=record['broker_review']:
        raise ValueError('The retained broker review differs from the shared publication')
    plan=replace(plan,household_recommendation_id=record['content_sha256'])
    review=review_plan(plan,s.portfolio,orders)
    if (state._state is not s or state._csv_mtimes()!=s.csv_mtimes
            or publisher.current(plan_path,shared.context(plan_path,plan_allocation.snapshot(s.portfolio,state.CONFIG,state.MAPPING)),
                                 publisher.selection(plan_path,context))!=record):
        raise ValueError('The shared recommendation changed during broker review')
    artifact,_,_,_=joint_store.load(plan_path,record['proposal_id'],s.csv_mtimes)
    family=artifact['envelope']['families'][record['root_label']]
    # Presentation fields are direct projections of the retained objects. They
    # carry no alternative selection authority or financial-value calculation.
    flow=dict(recommendation=dict(selected_candidate=record['candidate'],mandate=family['mandate'],
        feasibility=dict(hold=dict(cash_usd=float(s.portfolio.cash.amount),
            allocation={k:float(v) for k,v in calculate_exposure(list(s.portfolio.lots),state.MAPPING).items()}))),
        broker_review=plain)
    result=dict(kind='household_joint_recommendation_view',schema_version=1,
        allocation_id=record['target']['allocation_id'],publication=record,review=review,
        broker_review=plain,flow=flow,losses_realized_usd=plan.total_losses_harvested)
    return state.OptResult(plan,orders,result)
