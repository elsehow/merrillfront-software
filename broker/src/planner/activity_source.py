"""Read the native evidence receipt associated with realized exports."""
from pathlib import Path

from .merrillfront_facts import read_native


def load_activity(realized: Path) -> dict | None:
    evidence = read_native('activity', realized)
    return evidence['audit'] if evidence is not None else None


def activity_inputs(realized: Path) -> list[Path]:
    evidence = read_native('activity', realized)
    if evidence is None:
        return []
    manifest = Path(evidence['manifest'])
    return [manifest] + [(manifest.parent / entry['path']).resolve()
                         for entry in evidence['audit']['files'].values()]
