"""Hash a report and read the lots of a positions export with the offline importer."""
from __future__ import annotations

import hashlib
from pathlib import Path

from native_readers import read


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def previous_lots(path: Path) -> list[dict]:
    return read('activity-statement', 'prior-lots', path)
