"""Unit-test runtime state is always temporary, never a private installation."""
import pytest


@pytest.fixture(autouse=True)
def isolated_runtime_state(tmp_path,monkeypatch):
    monkeypatch.setenv('MERRILLFRONT_STATE_DIR',str(tmp_path/'runtime-state'))
