"""Staging invariants on an invented household; no private files or services."""
import copy
import contextlib
import io
import json
from types import SimpleNamespace
import pytest
import one_tool as tool
from synthetic_recipe_fixture import create


def stage(tmp_path,monkeypatch):
    plan,source,recipe,model=create(tmp_path/'inputs',monkeypatch)
    monkeypatch.setattr(tool.runtime,'calibration',lambda: b'# invented staging calibration\n')
    out=tmp_path/'study'
    with contextlib.redirect_stdout(io.StringIO()):
        tool.prepare(SimpleNamespace(plan=plan,out=out,recipe=None,source_revision='invented-source'))
    manifest=json.loads((out/'manifest.json').read_text())
    tool.verify(out,manifest)
    return plan,source,recipe,model,out,manifest


def test_explicit_recipes_cross_choices_and_preserve_source(tmp_path,monkeypatch):
    path,source,recipe,model,out,m=stage(tmp_path,monkeypatch)
    assert tool.yaml.safe_load(path.read_text())==source
    assert len(m['lives'])==4 and m['cases']==[]
    assert m['source_revision']=='invented-source'
    assert m['preferences_confirmed'] is False
    assert len(m['selection_sets'])==9
    for life in m['lives']:
        plan=tool.yaml.safe_load((out/f"{life['id']}-0.yaml").read_text())
        assert plan['income'][0]['end_year']==life['salary_end_year']
        family=next(p for p in plan['housing_needs'] if p['phase']=='family')
        assert family['start_year']==model['housing_move_year']
        assert family['spec']['beds']==life['family']['child_count']+1
        assert family['end_year']+1==life['family']['empty_nest_year']
        gift_year=max(c['birth_year'] for c in plan['children']['cohort'])+30
        gifts=[s for s in plan['expenses']['flexible'] if '_gift_' in s['name']]
        assert len(gifts)==2*life['family']['child_count']
        assert sum(s['amount_per_yr'] for s in gifts)==5000*life['family']['child_count']
        assert all(s['start_year']==s['end_year']==gift_year for s in gifts)
        template=tool.yaml.safe_load((out/plan['children']['template']).read_text())
        assert all(not s['name'].startswith('gift_') for s in template['streams'])
        assert plan['expenses']['essential'][0]['end_year']==2090
    (out/'calibration.toml').write_text('changed')
    with pytest.raises(ValueError,match='frozen input changed'):tool.verify(out,m)


def test_scaling_obeys_explicit_age_weights_and_preserves_growth(tmp_path,monkeypatch):
    _,source,recipe,model=create(tmp_path/'inputs',monkeypatch)
    original=copy.deepcopy(source)
    plan,life=tool.stage_life(source,recipe['lives'][0],source['children']['cohort'],1)
    template=plan['children']['template']
    tool.family_spending(plan,life)
    rows={s['name']:s for s in plan['expenses']['flexible']}
    assert rows['luxe_essentials_2034']['amount_per_yr']==1200
    assert rows['luxe_essentials_2036']['amount_per_yr']==pytest.approx(1200*1.01**2*(1+.25*.2/2))
    empty=life['family']['empty_nest_year']
    assert empty==2059
    assert rows[f'luxe_essentials_{empty}']['amount_per_yr']==pytest.approx(1200*1.01**(empty-2034))
    assert f'family_trip_domestic_{empty}' not in rows
    assert rows['empty_nest_travel']['start_year']==empty
    assert plan['children']['template']==template and source==original
    priorities=[g['priority'] for g in plan['goals']]
    assert len(priorities)==len(set(priorities))
    bound=[n for g in plan['goals'] for b in g['binds'] for n in b.get('lines',[])]
    assert len(bound)==len(set(bound))


def test_missing_recipe_does_not_load_saved_household(monkeypatch):
    monkeypatch.delenv('MERRILLFRONT_CAPACITY_RECIPE',raising=False)
    with pytest.raises(ValueError,match='MERRILLFRONT_CAPACITY_RECIPE'):tool.draft()


def test_unconfirmed_study_cannot_run_full_or_validation_exploration(tmp_path,monkeypatch):
    *_,out,m=stage(tmp_path,monkeypatch)
    with pytest.raises(ValueError,match='confirm'):
        tool.run(SimpleNamespace(out=out,bin=out/'unused',phase='search',smoke=False))
    with pytest.raises(ValueError,match='search only'):
        tool.run(SimpleNamespace(out=out,bin=out/'unused',phase='validation',smoke=False,exploratory=True))
