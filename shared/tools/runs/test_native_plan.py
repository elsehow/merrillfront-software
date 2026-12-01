from copy import deepcopy

import pytest

from tools.runs.native_plan import summarize


def row():
    goals=[dict(id='cash',priority=1),dict(id='overlap',priority=2),dict(id='home',priority=3)]
    def annual(months):
        return [dict(goal=g['id'],unit='housing_outcome' if g['id']=='home' else 'real_usd',
                     overlapping_credit=g['id']=='overlap',
                     years=[] if not months else [dict(year=2026,planned=20,funded=10)]) for g in goals]
    return dict(goal_scorecard=goals,household_resources=dict(worlds=dict(evaluation_date='2026-12-05'),paths=[
        dict(world_id=991,observation=dict(lifespan_months=2,goal_scores=[.5,.8,1.],
            goal_funding_by_year=annual(2),details=dict(essential_periods=[
                dict(month=0,need_usd=100,shortfall_usd=2),dict(month=1,need_usd=1000,shortfall_usd=0)]))),
        dict(world_id=992,observation=dict(lifespan_months=0,goal_scores=[0.,0.,0.],
            goal_funding_by_year=annual(0),details=dict(essential_periods=[])))]))


def test_native_plan_uses_lived_years_and_does_not_double_count_goals():
    result=summarize([row()],[991,992])
    assert result['ess']==50. # December's 2% shortfall is not diluted by January.
    assert result['goal']==50.
    assert result['goals'][0]['mean_score']==.25
    assert result['paths']==2 and result['detail'] is None
    assert result['unavailable_details']==['gift_per_child','housing_choice_probabilities']
    changed=row()
    # Neither overlapping credit nor a housing score is additional cash funding.
    changed['household_resources']['paths'][0]['observation']['goal_funding_by_year'][1]['years'][0]['funded']=10000
    changed['household_resources']['paths'][0]['observation']['goal_funding_by_year'][2]['years'][0]['funded']=10000
    assert summarize([changed],[991,992])['goal']==50.


def test_native_plan_missing_detail_is_unavailable_not_zero_and_roster_is_complete():
    original=row()
    changed=deepcopy(original)
    changed['household_resources']['paths'][0]['observation']['goal_funding_by_year']=None
    changed['household_resources']['paths'][0]['observation']['details']['essential_periods']=None
    result=summarize([changed],[991,992])
    assert result['goal'] is None and result['ess'] is None
    for worlds in ([991],[992,991],[991,992,993]):
        with pytest.raises(ValueError,match='roster'): summarize([original],worlds)
    second=deepcopy(original)
    second['goal_scorecard'][0]['priority']=3
    with pytest.raises(ValueError,match='definitions'): summarize([original,second],[991,992,991,992])
