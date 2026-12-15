"""Restore today's selected rebalance and recheck its frozen inputs and exact trades."""
from dataclasses import replace
import json
from pathlib import Path

from .. import clock
from ..joint_store import construct, restore_decimal
from ..optimizer.composition import validate_review
from ..optimizer.trade_plan import TradePlan
from ..optimizer.types import BuyOrder
from ..plan_review import review_plan
from .context import Context
from .goals import evaluate
from .records import trades_identity
from .workspace import Workspace, digest


def selected_orders(directory, config_dir, portfolio, target):
    plan, orders, _ = selected_with_model(directory, config_dir, portfolio, target)
    return plan, orders


def selected_with_model(directory, config_dir, portfolio, target):
    """Keep the exact model used to recheck the selected trades for pretrade."""
    ctx = Context(Workspace(directory), config_dir, clock.today())
    record = ctx.proposal
    if record is None:
        raise ValueError('Generate a rebalance proposal in the selected workspace first')
    ctx.require_policy_objective()
    if ctx.target[1] != target or ctx.portfolio != portfolio:
        raise ValueError('The displayed account or allocation differs from the saved rebalance')
    hashes = record.get('evidence_sha256', {})
    if 'execution' not in hashes:
        raise ValueError('Regenerate this older proposal to retain its exact executable trades')
    goals = evaluate(ctx, 'proposal')
    unmet = [goal.summary for goal in goals.values() if goal.status != 'satisfied']
    if unmet:
        raise ValueError('Refresh the saved rebalance: ' + ' · '.join(unmet))
    folder = Path(record['directory'])

    def evidence(name):
        try:
            value = json.loads((folder / (name + '.json')).read_text())
        except (OSError, ValueError) as error:
            raise ValueError('Cannot read the saved rebalance evidence: ' + name) from error
        if digest(value) != hashes[name]:
            raise ValueError('Saved rebalance evidence changed: ' + name)
        return value

    review = evidence('review')
    retained = json.loads(json.dumps(evidence('execution')), object_hook=restore_decimal)
    plan = replace(construct(TradePlan, retained['plan']), composition_review=review['composition_review'])
    orders = [construct(BuyOrder, row) for row in retained['orders']]
    if trades_identity(plan, orders) != record['trades_id']:
        raise ValueError('The retained trades differ from the selected rebalance')
    validate_review(plan, portfolio, orders, policy=ctx.composition_policy)
    from ..optimizer.joint_tax import assess_joint_plan
    _, model, warnings = ctx.base_inputs
    assessment = assess_joint_plan(model, plan, portfolio, ctx.cfg)
    if assessment != plan.tax_scenarios or tuple(warnings) + (model.provenance,) != plan.planning_warnings:
        raise ValueError('Household tax evidence changed; refresh the rebalance')
    if review_plan(plan, portfolio, orders)['plan_id'] != record['plan_id']:
        raise ValueError('Review changed since the rebalance was saved; refresh the proposal')
    if ctx.workspace.current('proposal') != record:
        raise ValueError('The selected rebalance changed during review')
    return plan, orders, model
