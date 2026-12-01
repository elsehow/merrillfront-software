"""Invented decision trees, independent of any saved household recipe."""
import json
import sys
from pathlib import Path
import pytest
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'runs'))
import tpaw_preview as preview


def declare(tmp_path,monkeypatch,*,forks=None):
    path=tmp_path/'policy-space.json'
    value=dict(schema_version=1,relative_risk_aversion=2,shares=[20,50,80],
        forks=forks or dict(root=dict(year=2040,parent=None,lives=['career','leisure']),
                           later=dict(year=2045,parent='root',lives=['career'])))
    path.write_text(json.dumps(value))
    monkeypatch.setenv('MERRILLFRONT_POLICY_SPACE',str(path))
    return path,value


def test_arbitrary_declared_tree_not_eighteen_household_lives(tmp_path,monkeypatch):
    _,value=declare(tmp_path,monkeypatch)
    assert preview.fork_tree([dict(id='career'),dict(id='leisure')])==value['forks']
    assert preview.risk_aversion()==2
    assert preview.checked_chain([dict(life='career',until_year=2045,held_stock=.5)],
                                 [dict(id='career')])


@pytest.mark.parametrize('mutation',[
    lambda f:f['root'].update(lives=['career']),
    lambda f:f['later'].update(parent='later'),
    lambda f:f['later'].update(year=2040),
    lambda f:f.update(duplicate=dict(year=2045,parent='root',lives=['career'])),
    lambda f:f['later'].update(lives=['missing']),
])
def test_invalid_tree_rejected_before_any_native_work(tmp_path,monkeypatch,mutation):
    path,value=declare(tmp_path,monkeypatch);mutation(value['forks'])
    path.write_text(json.dumps(value))
    with pytest.raises(ValueError): preview.fork_tree([dict(id='career'),dict(id='leisure')])


def test_missing_declaration_never_substitutes_household_defaults(monkeypatch):
    monkeypatch.delenv('MERRILLFRONT_POLICY_SPACE',raising=False)
    with pytest.raises(ValueError,match='MERRILLFRONT_POLICY_SPACE'): preview.risk_aversion()
