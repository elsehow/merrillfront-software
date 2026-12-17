"""Planner inputs and review for the native lot optimizer.

Rust constructs the search model from the shared tax graph, fits whole
purchases and rebooks the orders for annual assessment.
"""

from .. import _exports

__all__, __getattr__ = _exports(__name__, {
    "types": ("BuyOrder", "LotAction", "OptLot", "OptimizerResult", "ProblemData", "SymbolInfo",),
    "trade_plan": ("BuyAction", "SellAction", "TradePlan",),
    "errors": ("MissingSwapTargetError", "OptimizerError", "PostconditionViolation",),
    "classify": ("classify_lots", "partition_symbols_by_lt", "should_defer_for_lt",),
    "direction": ("BuyDirection", "compute_buy_directions",),
    "validate": ("Violation", "validate_plan",),
    "orchestrator": ("compute_optimal_actions",),
    "stages": ("OptimizerInputs",),
    "composition": ("CompositionPolicy",),
    "solver": ("build_and_solve", "filter_rebal_lots",),
})
