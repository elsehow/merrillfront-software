"""Verify the installed Rust readers against the original invented fixtures."""
import hashlib
import json
import xml.etree.ElementTree as ET

import pytest

from flex import normalize, verify_bundle, write_bundle
from flex_fixture import fixture
from tools.facts import native_readers, provider_tables
from tools.facts.test_provider_tables import ISHARES_LAYOUTS, SCHWAB_LAYOUTS


@pytest.mark.parametrize(('scale', 'positions_sha', 'realized_sha', 'audit_sha'), [
    (None, '91c00c855c53d6c4f9198f65d8e6b3ac64502eec16e5931603203fce544c8a8b',
           '5e0e5707fad84681f19fea5eb65524ebd58b406048f44184996ea911f7ebdcd5',
           '00bdffc6c0e74575f6479ff71caba1620464d073c5a65cc93e93c78a619f69c9'),
    (4, '5c214d87f85b5e80bfb105bcb5edab9d8c2fb18439e03bcecaead54c2c8abd59',
        '86447d57c6c10aaa5271ed02c4affa3935f7b2bd69d2e76617bf13af75360e7b',
        '936263485679090fb72e7ff19ba20b8c29f2591d8bce8b40b75b207a673b67bb'),
    (7, 'a92d4311e81ae843b346de109c686c13720776ae3e5a41b81e08336197fc8638',
        'de9c319bf77326f304f9985c4c68d891687980171e294ee945165ecc963544fc',
        'c9377cbd2ad67615047186c369ea964ba88b4202cfc6287a9d07bf35ca320e4f'),
])
def test_flex_reproduces_original_python_derivatives(tmp_path, scale, positions_sha, realized_sha, audit_sha):
    root = fixture()
    for row in root.iter():
        for field, value in tuple(row.attrib.items()):
            if scale is not None and 'date' not in field.lower() and value.lstrip('-').isdigit():
                row.set(field, value + '.' + '0' * scale)
    source = tmp_path / 'invented.xml'
    ET.ElementTree(root).write(source, encoding='utf-8')
    positions, realized, audit = normalize(source)
    assert hashlib.sha256(positions).hexdigest() == positions_sha
    assert hashlib.sha256(realized).hexdigest() == realized_sha
    assert native_readers.read('flex', 'check', source) == audit
    manifest = write_bundle(source, tmp_path / 'nested' / 'bundle')
    verified = verify_bundle(manifest)
    canonical = json.dumps(verified, sort_keys=True, separators=(',', ':')).encode()
    assert hashlib.sha256(canonical).hexdigest() == audit_sha


def test_all_supported_provider_layouts_report_the_original_hash():
    for provider, layouts in (('ishares', ISHARES_LAYOUTS), ('schwab', SCHWAB_LAYOUTS)):
        for raw in layouts.values():
            assert native_readers.read_reference(provider, raw)['source_sha256'] == hashlib.sha256(raw).hexdigest()


def test_reference_and_flex_require_the_configured_importer(tmp_path, monkeypatch):
    monkeypatch.setenv('MERRILLFRONT_BIN_DIR', str(tmp_path))
    with pytest.raises(ValueError, match='directory containing mf-broker-import'):
        provider_tables.ishares_source(ISHARES_LAYOUTS['csv'])
    with pytest.raises(ValueError, match='directory containing mf-broker-import'):
        normalize(tmp_path / 'source.xml')


def test_reader_resolves_the_packaged_binary_without_override(tmp_path, monkeypatch):
    native_binary = native_readers.binary()
    monkeypatch.delenv('MERRILLFRONT_BIN_DIR', raising=False)
    monkeypatch.setattr(native_readers, '__file__', str(tmp_path / 'shared/tools/facts/native_readers.py'))
    executable = tmp_path / 'bin/mf-broker-import'
    executable.parent.mkdir()
    executable.symlink_to(native_binary)
    source = native_readers.read('reference', 'ishares-observations', '-',
        input_bytes=ISHARES_LAYOUTS['csv'])
    assert source['fund_name'] == 'iShares Invented Fund'
