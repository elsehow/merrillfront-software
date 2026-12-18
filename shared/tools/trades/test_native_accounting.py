import pytest

from . import native_accounting as accounting
from .native_market import sha


def fixture(tmp_path):
    path = tmp_path/'source.json'
    # Transport treats these bytes as opaque. Rust alone admits their contents.
    path.write_bytes(b'{ "synthetic_transport_only": true }\n')
    return dict(path=str(path.resolve()), sha256=sha(path))


def test_source_requires_an_exact_unchanged_file_identity(tmp_path):
    item = fixture(tmp_path)
    assert accounting.source(dict(opening_accounting=item)) == item
    assert accounting.source({}) is None
    for invalid in (dict(item, sha256='0'*64), dict(item, sha256='short'), dict(item, extra=1),
                    dict(item, path='source.json')):
        with pytest.raises(ValueError, match='exact file identity|changed after binding'):
            accounting.source(dict(opening_accounting=invalid))


def test_configured_sources_select_lives_without_inference(tmp_path):
    item = fixture(tmp_path)
    configured = {'a': item, 'b': item}
    assert accounting.sources(configured, ['b']) == {'b': item}
    assert accounting.sources(configured) == configured
    assert accounting.sources(None) is None
    for invalid in ({}, [], {'a': None}, {'': item}):
        with pytest.raises(ValueError):
            accounting.sources(invalid)
    with pytest.raises(ValueError, match='missing a selected life'):
        accounting.sources(configured, ['c'])
