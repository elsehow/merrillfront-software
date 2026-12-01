"""An explicitly selected working directory for one household's rebalance runs.

The workspace holds only what this workflow adds: the manifest naming the
composition data to use, the owner's recorded confirmations, frozen quotes,
the pinned composition bundle and saved proposals. Broker reports, the
household plan and the broker configuration stay where the installation
already keeps them.

Every record is immutable and addressed by its content hash; `current.json`
is the only pointer that moves. Nothing here is discovered from the current
directory or the checkout.
"""
from __future__ import annotations

from copy import deepcopy
from datetime import date
from decimal import Decimal
import errno
import fcntl
import hashlib
import json
import math
import os
from pathlib import Path
import tempfile

MANIFEST = 'rebalance.json'
KINDS = ('mandate', 'policy', 'tax', 'bundle', 'quotes', 'proposal')
COMPOSITION_KEYS = ('catalog', 'store', 'security_master', 'direct_securities')


def plain(value):
    """JSON-safe copy with exact decimals and ISO dates kept as text."""
    if isinstance(value, dict):
        return {str(k): plain(v) for k, v in value.items()}
    if isinstance(value, (list, tuple, set, frozenset)):
        items = [plain(v) for v in value]
        return sorted(items, key=str) if isinstance(value, (set, frozenset)) else items
    if isinstance(value, (Decimal, date, Path)):
        return str(value)
    if hasattr(value, 'item') and not isinstance(value, (str, bytes)):
        value = value.item()  # numpy scalars from the solver
    if isinstance(value, float) and not math.isfinite(value):
        return str(value)
    return value


def digest(value):
    """The sealed-artifact convention used by the shared composition tools."""
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':'),
                                     allow_nan=False).encode()).hexdigest()


def seal(packet):
    result = deepcopy(packet)
    result.pop('content_sha256', None)
    result['content_sha256'] = digest(result)
    return result


def file_digest(*paths):
    result = hashlib.sha256()
    for path in paths:
        result.update(Path(path).read_bytes())
    return result.hexdigest()


def _write_atomically(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    handle, name = tempfile.mkstemp(prefix='.' + path.name + '-', dir=path.parent)
    try:
        with os.fdopen(handle, 'w') as stream:
            stream.write(text)
        os.replace(name, path)
    finally:
        Path(name).unlink(missing_ok=True)


def _outside_software(root):
    software = [Path(__file__).resolve().parents[3]]
    if os.environ.get('MERRILLFRONT_APP_ROOT'):
        software.append(Path(os.environ['MERRILLFRONT_APP_ROOT']).resolve())
    if any(root.is_relative_to(s) or s.is_relative_to(root) for s in software):
        raise ValueError('A rebalance workspace must be outside both installed applications')


def template():
    return dict(schema_version=1, kind='rebalance_workspace',
                composition=dict(catalog=None, store=None, security_master=None, direct_securities=None),
                additional_holdings=[])


def create(root, operator_file):
    """Write a new workspace with an empty manifest and the operator instructions."""
    root = Path(root).expanduser().resolve()
    _outside_software(root)
    if (root / MANIFEST).exists():
        raise ValueError('Workspace already exists; edit its rebalance.json instead')
    root.mkdir(parents=True, exist_ok=True)
    _write_atomically(root / MANIFEST, json.dumps(template(), indent=2) + '\n')
    written = [root / MANIFEST]
    for name, text in (('AGENTS.md', Path(operator_file).read_text()), ('CLAUDE.md', '@AGENTS.md\n')):
        if not (root / name).exists():
            _write_atomically(root / name, text)
            written.append(root / name)
    return written


class Workspace:
    def __init__(self, root):
        root = Path(root).expanduser().resolve()
        _outside_software(root)
        if not (root / MANIFEST).is_file():
            raise ValueError(f'{root} is not a rebalance workspace; create one with `portfolio rebalance init`')
        self.root = root
        manifest = json.loads((root / MANIFEST).read_text())
        if (not isinstance(manifest, dict) or manifest.get('schema_version') != 1
                or manifest.get('kind') != 'rebalance_workspace'
                or not isinstance(manifest.get('composition'), dict)
                or set(manifest['composition']) - set(COMPOSITION_KEYS)
                or set(manifest) - {'schema_version', 'kind', 'composition', 'additional_holdings'}):
            raise ValueError('Unsupported rebalance.json; see the workspace section of the rebalance CLI guide')
        holdings = manifest.get('additional_holdings', [])
        if not isinstance(holdings, list) or any(
                not isinstance(h, dict) or set(h) != {'symbol', 'asset_class', 'value_usd'} for h in holdings):
            raise ValueError('additional_holdings entries need exactly symbol, asset_class and value_usd')
        for holding in holdings:
            if holding['asset_class'] not in ('Equity', 'Reit', 'Bond', 'Cash'):
                raise ValueError('additional_holdings asset_class must be Equity, Reit, Bond or Cash')
            try:
                finite = Decimal(str(holding['value_usd'])).is_finite()
            except ArithmeticError:
                finite = False
            if not finite:
                raise ValueError('additional_holdings value_usd must be a decimal amount in USD')
        self.manifest = manifest

    # -- manifest ---------------------------------------------------------
    def location(self, key):
        """A composition input named in the manifest, or None when not yet set."""
        value = self.manifest['composition'].get(key)
        if not value:
            return None
        path = Path(value).expanduser()
        return (path if path.is_absolute() else self.root / path).resolve()

    def set_location(self, key, path):
        """Name a composition input in the manifest; nothing else in it changes."""
        if key not in COMPOSITION_KEYS:
            raise ValueError('Unknown composition input: ' + key)
        self.manifest['composition'][key] = str(path)
        _write_atomically(self.root / MANIFEST, json.dumps(self.manifest, indent=2) + '\n')

    @property
    def additional_holdings(self):
        return tuple(self.manifest.get('additional_holdings', []))

    # -- immutable records -------------------------------------------------
    def _pointer(self):
        path = self.root / 'current.json'
        return json.loads(path.read_text()) if path.exists() else {}

    def record_path(self, kind, identity):
        return self.root / 'records' / kind / (identity + '.json')

    def current(self, kind):
        """The selected record of this kind, verified against its own hash."""
        if kind not in KINDS:
            raise ValueError('Unknown record kind: ' + kind)
        identity = self._pointer().get(kind)
        if identity is None:
            return None
        record = json.loads(self.record_path(kind, identity).read_text())
        if seal(record) != record or record['content_sha256'] != identity or record.get('kind') != kind:
            raise ValueError(f'The saved {kind} record changed after it was written; record it again')
        return record

    def put(self, kind, payload):
        """Save a new record and select it. Earlier records are kept unchanged."""
        if kind not in KINDS:
            raise ValueError('Unknown record kind: ' + kind)
        record = seal(dict(plain(payload), schema_version=1, kind=kind))
        path = self.record_path(kind, record['content_sha256'])
        if not path.exists():
            _write_atomically(path, json.dumps(record, indent=2, sort_keys=True) + '\n')
        with (self.root / 'current.lock').open('a') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            pointer = self._pointer()
            pointer[kind] = record['content_sha256']
            _write_atomically(self.root / 'current.json', json.dumps(pointer, indent=2, sort_keys=True) + '\n')
        return record

    def save_proposal(self, proposal, files, *, select=True):
        """Publish one complete evidence bundle before moving the current pointer."""
        hashes = {name: digest(value) for name, value in files.items()}
        run_id = digest(dict(proposal=proposal, evidence=hashes))
        parent = self.root / 'proposals'
        parent.mkdir(exist_ok=True)
        directory = parent / f'{proposal["as_of"]}-{run_id}'
        payload = dict(proposal, run_id=run_id, evidence_sha256=hashes, directory=str(directory))
        record = seal(dict(payload, schema_version=1, kind='proposal'))
        artifacts = dict(proposal=record, **files)
        with tempfile.TemporaryDirectory(dir=parent, prefix='.saving-') as temporary:
            stage = Path(temporary) / 'bundle'
            stage.mkdir(mode=0o700)
            for name, value in artifacts.items():
                path = stage / (name.replace('_', '-') + '.json')
                path.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')
            try:
                stage.rename(directory)
            except OSError as error:
                if error.errno not in (errno.EEXIST, errno.ENOTEMPTY):
                    raise
                # A retry or concurrent writer must have published identical evidence.
                for path in stage.iterdir():
                    if file_digest(path) != file_digest(directory / path.name):
                        raise ValueError('Existing proposal directory differs from its run identity')
        return self.put('proposal', payload) if select else record

    def new_directory(self, *parts):
        """A directory that must not already exist: outputs are never overwritten."""
        path = self.root.joinpath(*parts)
        path.mkdir(parents=True, exist_ok=False)
        return path
