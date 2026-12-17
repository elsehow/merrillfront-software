"""The production transition workflow entry point."""

from dataclasses import replace

from .optimizer import OptimizerInputs, compute_optimal_actions
from .optimizer.trade_plan import TradePlan


def compute_transition_plan(inputs: OptimizerInputs) -> TradePlan:
    """One production plan; uncalibrated convenience bonuses are retired.

    The only per-position value is the owner-stated ``position_hassle_usd``.
    """
    if inputs.config.simplification_value_per_symbol != 0 or inputs.simplification_value not in (None, 0):
        raise ValueError('Simplification bonuses are retired; use the recommended plan without a bonus')
    hassle = float(inputs.config.position_hassle_usd)
    if hassle < 0:
        raise ValueError('position_hassle_usd must be non-negative')
    return compute_optimal_actions(replace(inputs, simplification_value=hassle))
