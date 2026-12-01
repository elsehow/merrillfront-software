from pathlib import Path
import subprocess
import pytest
from tools.migration.baseline import capture, verify, restore


def test_private_archive_preserves_ignored_evidence_and_detects_tampering(tmp_path):
    source=tmp_path/'source with spaces'; source.mkdir()
    subprocess.run(['git','init',str(source)],check=True,capture_output=True)
    subprocess.run(['git','-C',str(source),'-c','user.name=Fixture','-c','user.email=fixture@example.invalid','commit','--allow-empty','-m','fixture'],check=True,capture_output=True)
    (source/'.gitignore').write_text('private/\n')
    (source/'private').mkdir(); (source/'private/evidence.xml').write_text('invented evidence')
    (source/'target').mkdir(); (source/'target/rebuildable').write_text('build')
    (source/'reference').symlink_to('private/evidence.xml')
    dest=tmp_path/'archive'
    record=capture(source,dest)
    assert record['export_authorized'] is False
    assert 'private/evidence.xml' in record['files']
    assert 'target/rebuildable' not in record['files']
    assert verify(dest)==len(record['files'])
    (source/'private/evidence.xml').write_text('new evidence')
    restored=tmp_path/'restored'
    restore(dest,restored)
    assert (restored/'private/evidence.xml').read_text()=='invented evidence'
    (dest/'objects'/record['files']['private/evidence.xml']['sha256']).write_text('tampered')
    with pytest.raises(ValueError,match='manifest'): verify(dest)


def test_reject_nested_archive(tmp_path):
    with pytest.raises(ValueError,match='outside'): capture(tmp_path,tmp_path/'archive')
