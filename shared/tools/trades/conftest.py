"""Unit-test runtime state is always temporary, never a private installation."""
import pytest


@pytest.fixture(autouse=True)
def isolated_runtime_state(tmp_path,monkeypatch):
    monkeypatch.setenv('MERRILLFRONT_STATE_DIR',str(tmp_path/'runtime-state'))
    import json
    space=tmp_path/'policy-space.json'
    space.write_text(json.dumps(dict(schema_version=1,relative_risk_aversion=.79,shares=[60,80],
        forks=dict(root=dict(year=2027,parent=None,lives=['a','b'])))))
    monkeypatch.setenv('MERRILLFRONT_POLICY_SPACE',str(space))
