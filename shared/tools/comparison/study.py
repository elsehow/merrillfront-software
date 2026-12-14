"""Sealed study artifacts: write once, read back unchanged; never runs a simulator."""
from copy import deepcopy
import json
from pathlib import Path

from .contract import seal


def write(path, value):
    with Path(path).open('x') as stream:
        json.dump(value, stream, indent=2, sort_keys=True, allow_nan=False)
        stream.write('\n')


def read_sealed(path):
    value = json.loads(Path(path).read_text())
    if seal(value) != value:
        raise ValueError('changed sealed artifact: ' + str(path))
    return value


def headers(packet):
    result = deepcopy(packet)
    result.pop('content_sha256', None)
    for arm in result['arms']:
        # Source identity binds the completed export, unavailable before a run.
        arm['provenance'].pop('source', None)
        arm['outcomes'] = []
    result['arms'].sort(key=lambda a: a['id'])
    return result
