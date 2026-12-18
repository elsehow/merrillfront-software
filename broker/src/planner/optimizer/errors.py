"""Typed exception hierarchy for order-review failures.

All domain failures inherit from `OptimizerError` so callers can
`except OptimizerError` to handle the whole class without enumerating every
subtype. Infrastructure errors (network, file IO) keep their stdlib types.
"""

from __future__ import annotations

from .validate import Violation


class OptimizerError(Exception):
    """Base class for all optimizer domain errors."""


class PostconditionViolation(OptimizerError):
    """The rounded-basket verifier rejected the plan.

    Carries the structured violations so callers can inspect each one
    without parsing the message string.
    """

    def __init__(self, violations: tuple[Violation, ...]) -> None:
        self.violations = violations
        super().__init__(
            "Trade plan validation failed: "
            + "; ".join(v.message for v in violations)
        )
