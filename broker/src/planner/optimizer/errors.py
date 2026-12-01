"""Typed exception hierarchy for optimizer pipeline failures.

All optimizer-domain failures inherit from `OptimizerError` so callers
(routes, CLI, tests) can `except OptimizerError` to handle the whole
class without enumerating every subtype.

These cover *domain* failures — bad inputs, infeasible plans, postcondition
violations. Infrastructure errors (network, file IO) keep their stdlib types.
"""

from __future__ import annotations

from .validate import Violation


class OptimizerError(Exception):
    """Base class for all optimizer domain errors."""


class MissingSwapTargetError(OptimizerError):
    """A fund has harvestable losses but no wash-safe swap target configured.

    Without a swap target, harvesting the loss would create a wash sale
    (sell at a loss, buy back the same fund). Add an equivalent in
    equivalents.yaml.
    """

    def __init__(self, symbol: str) -> None:
        self.symbol = symbol
        super().__init__(
            f"{symbol} has harvestable losses but no swap target "
            f"in equivalents.yaml. Add a wash-safe alternate."
        )


class PostconditionViolation(OptimizerError):
    """The validator rejected the solver's plan after the fact.

    Carries the structured violations so callers can inspect each one
    without parsing the message string.
    """

    def __init__(self, violations: tuple[Violation, ...]) -> None:
        self.violations = violations
        super().__init__(
            "Trade plan validation failed: "
            + "; ".join(v.message for v in violations)
        )
