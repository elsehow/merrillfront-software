"""Planner inputs and order review for the rebalancing rule.

Rust decides the basket; this package bundles its inputs, fits whole-share
orders and rebooks them for the company review and annual tax assessment.
"""

from .. import _exports

__all__, __getattr__ = _exports(__name__, {
    "types": ("BuyOrder",),
    "trade_plan": ("BuyAction", "SellAction", "TradePlan",),
    "errors": ("OptimizerError", "PostconditionViolation",),
    "validate": ("Violation",),
    "inputs": ("OptimizerInputs",),
    "composition": ("CompositionPolicy",),
})
