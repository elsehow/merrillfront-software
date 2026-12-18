"""The shape of a violation the rounded-basket verifier reports."""

from dataclasses import dataclass


@dataclass(frozen=True)
class Violation:
    """A single trade-plan constraint violation."""

    kind: str
    message: str
