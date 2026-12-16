"""Verify the installed Rust readers against the original invented fixtures."""
from pathlib import Path
import hashlib
import xml.etree.ElementTree as ET

import pytest

from flex import normalize, verify_bundle, write_bundle
from flex_fixture import fixture
from tools.facts import native_readers, provider_tables
from tools.facts.test_provider_tables import ISHARES_LAYOUTS, SCHWAB_LAYOUTS


@pytest.fixture
def native_binary():
    binary = native_readers.binary()
    if binary is None:
        pytest.skip('Build mf-broker-import and set MERRILLFRONT_BIN_DIR to exercise native parity')
    return binary


@pytest.mark.parametrize('scale', [None, 4, 7])
def test_flex_replays_original_python_derivatives(tmp_path, monkeypatch, native_binary, scale):
    root = fixture()
    for row in root.iter():
        for field, value in tuple(row.attrib.items()):
            if scale is not None and 'date' not in field.lower() and value.lstrip('-').isdigit():
                row.set(field, value + '.' + '0' * scale)
    source = tmp_path / 'invented.xml'
    ET.ElementTree(root).write(source, encoding='utf-8')
    with monkeypatch.context() as legacy:
        legacy.delenv('MERRILLFRONT_BIN_DIR')
        expected = normalize(source)
        original = write_bundle(source, tmp_path / 'old')
        original_audit = verify_bundle(original)
    assert normalize(source) == expected
    assert verify_bundle(original) == original_audit
    output = native_readers.read('flex', 'write', source, tmp_path / 'new')
    with monkeypatch.context() as legacy:
        legacy.delenv('MERRILLFRONT_BIN_DIR')
        assert verify_bundle(Path(output['manifest'])) == original_audit


def test_all_supported_provider_layouts_report_the_original_hash(native_binary):
    for provider, layouts in (('ishares', ISHARES_LAYOUTS), ('schwab', SCHWAB_LAYOUTS)):
        for raw in layouts.values():
            assert native_readers.read_reference(provider, raw)['source_sha256'] == hashlib.sha256(raw).hexdigest()


def test_provider_tables_require_the_configured_importer(tmp_path, monkeypatch):
    monkeypatch.setenv('MERRILLFRONT_BIN_DIR', str(tmp_path))
    with pytest.raises(ValueError, match='directory containing mf-broker-import'):
        provider_tables.ishares_source(ISHARES_LAYOUTS['csv'])


def test_required_reader_resolves_the_packaged_binary_without_override(tmp_path, monkeypatch, native_binary):
    monkeypatch.delenv('MERRILLFRONT_BIN_DIR', raising=False)
    monkeypatch.setattr(native_readers, '__file__', str(tmp_path / 'shared/tools/facts/native_readers.py'))
    executable = tmp_path / 'bin/mf-broker-import'
    executable.parent.mkdir()
    executable.symlink_to(native_binary)
    source = native_readers.read('reference', 'ishares-observations', '-',
        input_bytes=ISHARES_LAYOUTS['csv'], required=True)
    assert source['fund_name'] == 'iShares Invented Fund'
