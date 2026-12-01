import hashlib
import io
import tarfile
from pathlib import Path

import pytest
from tools.migration.install_node import extract, specification


def archive(tmp_path, name='node-example/bin/node'):
    path = tmp_path/'node.tar.gz'
    with tarfile.open(path,'w:gz') as stream:
        entry = tarfile.TarInfo(name)
        entry.size = 4
        stream.addfile(entry,io.BytesIO(b'test'))
    return path, hashlib.sha256(path.read_bytes()).hexdigest()


def test_checksum_and_root_checked_before_install(tmp_path):
    source, digest = archive(tmp_path)
    with pytest.raises(ValueError,match='checksum'):
        extract(source,tmp_path/'bad','0'*64,'node-example')
    assert not (tmp_path/'bad').exists()
    path = extract(source,tmp_path/'good',digest,'node-example')
    assert (path/'bin/node').read_bytes()==b'test'


def test_unexpected_archive_root_is_rejected(tmp_path):
    source, digest = archive(tmp_path,'unexpected/bin/node')
    with pytest.raises(ValueError,match='archive root'):
        extract(source,tmp_path/'bad',digest,'node-example')
    assert not (tmp_path/'bad').exists()


def test_declared_platform_pins_match_node_version():
    for architecture in ('darwin-arm64','linux-arm64','linux-x64'):
        version, filename, digest = specification(architecture)
        assert filename==f'node-v{version}-{architecture}.tar.gz'
        assert len(digest)==64 and int(digest,16)>0
    with pytest.raises(ValueError,match='checksum'):
        specification('unsupported')
