"""Read the native evidence receipt associated with realized exports."""
from pathlib import Path

from .merrillfront_facts import read_native


def load_activity(realized: Path) -> dict | None:
    evidence = read_native('activity', realized)
    return evidence['audit'] if evidence is not None else None

