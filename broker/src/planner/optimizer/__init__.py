"""MIP-based portfolio optimizer for tax-loss harvesting and consolidation.

Solves a single-period mixed-integer linear program that jointly optimizes:
- ETF loss harvesting (sell outright vs swap to equivalent)
- Individual stock loss harvesting
- Stock consolidation (sell individual stocks, buy VTI)
- Cash rebalancing across asset classes

The tax function is piecewise-linear with a convex kink at z = -$3,000,
allowing a clean LP encoding with no indicator binaries.
"""

# Public API — types
from .types import BuyOrder, LotAction, OptLot, OptimizerResult, ProblemData, SymbolInfo

# Public API — trade plan
from .trade_plan import BuyAction, SellAction, TradePlan

# Public API — errors
from .errors import MissingSwapTargetError, OptimizerError, PostconditionViolation

# Public API — classification
from .classify import classify_lots, partition_symbols_by_lt, should_defer_for_lt

# Public API — direction
from .direction import BuyDirection, compute_buy_directions

# Public API — validation
from .validate import Violation, validate_plan

# Public API — orchestrator
from .orchestrator import compute_optimal_actions
from .stages import OptimizerInputs
from .composition import CompositionPolicy

# Public API — solver
from .solver import build_and_solve, filter_rebal_lots

__all__ = [
    # Types
    "BuyAction",
    "BuyDirection",
    "BuyOrder",
    "LotAction",
    "OptLot",
    "OptimizerResult",
    "ProblemData",
    "SellAction",
    "SymbolInfo",
    "TradePlan",
    "Violation",
    # Errors
    "MissingSwapTargetError",
    "OptimizerError",
    "PostconditionViolation",
    # Classification
    "classify_lots",
    "compute_buy_directions",
    "partition_symbols_by_lt",
    "should_defer_for_lt",
    # Orchestrator
    "OptimizerInputs",
    "CompositionPolicy",
    "compute_optimal_actions",
    # Solver
    "build_and_solve",
    "filter_rebal_lots",
    # Validation
    "validate_plan",
]
