import hashlib
import importlib.util
import io
from pathlib import Path

import pytest

spec = importlib.util.spec_from_file_location('bootstrap', Path(__file__).with_name('bootstrap_linux.py'))
bootstrap = importlib.util.module_from_spec(spec)
spec.loader.exec_module(bootstrap)


def test_dependency_digest_must_match_before_execution(tmp_path, monkeypatch):
    monkeypatch.setattr(bootstrap, 'urlopen', lambda *a, **k: io.BytesIO(b'invented dependency'))
    with pytest.raises(ValueError, match='checksum'):
        bootstrap.download('https://example.invalid/dependency', tmp_path/'bad', '0'*64)
    bootstrap.download('https://example.invalid/dependency', tmp_path/'good',
                       hashlib.sha256(b'invented dependency').hexdigest())
    assert (tmp_path/'good').read_bytes() == b'invented dependency'


def test_root_execution_stops_before_network_or_files(monkeypatch):
    monkeypatch.setattr(bootstrap.os, 'geteuid', lambda: 0)
    monkeypatch.setattr(bootstrap, 'download', lambda *a, **k: pytest.fail('must not download'))
    with pytest.raises(ValueError, match='unprivileged'):
        bootstrap.main()
