"""Typed exception hierarchy for order-review failures.

Domain failures carry structured data so callers can inspect them without
parsing the message string. Infrastructure errors (network, file IO) keep
their stdlib types.
"""

from __future__ import annotations

from .validate import Violation


class PostconditionViolation(ValueError):
    """The books rejected the basket: an expected refusal, with its reasons.

    Carries the structured violations so callers can inspect each one
    without parsing the message string.
    """

    def __init__(self, violations: tuple[Violation, ...]) -> None:
        self.violations = violations
        super().__init__(
            "Trade plan validation failed: "
            + "; ".join(v.message for v in violations)
        )
