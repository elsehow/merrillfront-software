from pathlib import Path

import pytest

from tools.housing_snapshot import capture


def test_capture_requires_a_new_external_destination(tmp_path, monkeypatch):
    app = tmp_path/'app'; app.mkdir()
    monkeypatch.setattr(capture, 'REPO', str(app))
    for value in (None, Path('relative')):
        with pytest.raises(ValueError, match='absolute'):
            capture.output_directory(value)
    with pytest.raises(ValueError, match='outside installed'):
        capture.output_directory(app/'data')
    old = tmp_path/'previous'; old.mkdir()
    with pytest.raises(ValueError, match='new output'):
        capture.output_directory(old)
    link = tmp_path/'alias'; link.symlink_to(app, target_is_directory=True)
    with pytest.raises(ValueError, match='outside installed'):
        capture.output_directory(link/'new-data')
    assert capture.output_directory(tmp_path/'new-private-data') == tmp_path/'new-private-data'
