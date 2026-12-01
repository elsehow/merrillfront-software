"""Retain native reference observations; no forecasts or accounting in Python.

These are the deterministic control's observations, never sampled study worlds.
Reading them does not adopt them for a changed household, date or policy.
"""
import hashlib
import json
from pathlib import Path

from tools.comparison.native_audit import sha


def validate(artifact, completed):
    """Validate transport identity without recreating native numeric observations."""
    if not isinstance(completed, dict):
        raise ValueError('Invalid retained reference receipt')
    identity = completed['input_sha256']
    if (not isinstance(identity, str) or len(identity) != 64
            or any(c not in '0123456789abcdef' for c in identity)):
        raise ValueError('Invalid retained reference identity')
    if (not isinstance(artifact, dict)
            or set(artifact) != {'schema_version', 'kind', 'receipt', 'observations_json'}
            or artifact['schema_version'] != 1
            or artifact['kind'] != 'conditional_accounted_reference'
            or artifact['receipt'] != completed
            or type(completed.get('reference_worlds_generated')) is not int
            or completed['reference_worlds_generated'] != 1
            or type(completed.get('months')) is not int
            or completed.get('scoring_futures_used') is not False
            or not isinstance(artifact['observations_json'], str)):
        raise ValueError('Retained reference differs from the completed native receipt')
    raw = artifact['observations_json']
    if hashlib.sha256(raw.encode()).hexdigest() != completed['observation_sha256']:
        raise ValueError('Retained native reference observation hash differs')
    observations = json.loads(raw)
    if (not isinstance(observations, dict)
            or observations.get('binding') != identity
            or not isinstance(observations.get('months'), list)
            or not observations['months']
            or len(observations['months']) != completed['months']):
        raise ValueError('Retained native reference binding or horizon differs')


def embedded(descriptor):
    """Copy a verified artifact into an immutable publication, preserving bytes."""
    raw = Path(descriptor['path']).read_bytes()
    if hashlib.sha256(raw).hexdigest() != descriptor['sha256']:
        raise ValueError('Retained native reference artifact changed')
    artifact = json.loads(raw)
    completed = artifact['receipt']
    validate(artifact, completed)
    if any(descriptor[k] != completed[k]
           for k in ('input_sha256', 'observation_sha256', 'months')):
        raise ValueError('Retained native reference differs from its descriptor')
    return artifact


def retained(directory, completed, *, required=False):
    if completed is None:
        if required:
            raise ValueError('The recommendation requires its captured native reference')
        return None
    identity = completed['input_sha256']
    if (not isinstance(identity, str) or len(identity) != 64
            or any(c not in '0123456789abcdef' for c in identity)):
        raise ValueError('Invalid retained reference identity')
    path = Path(directory)/'audit'/'accounted-references'/f'{identity}.json'
    if not path.resolve().is_relative_to(Path(directory).resolve()):
        raise ValueError('Retained native reference is outside its audit directory')
    if not path.exists():
        if required:
            raise ValueError('Captured native reference observations are missing')
        return None
    artifact_bytes = path.read_bytes()
    artifact = json.loads(artifact_bytes)
    validate(artifact, completed)
    artifact_hash = hashlib.sha256(artifact_bytes).hexdigest()
    if sha(path) != artifact_hash:
        raise ValueError('Retained native reference changed while reading')
    return dict(path=str(path.resolve()), sha256=artifact_hash, input_sha256=identity,
                observation_sha256=completed['observation_sha256'], months=completed['months'])
