from copy import deepcopy

import pytest

from tools.runs.native_plan import summarize


def row():
    def observation(months, planned, paid, wealth, essential):
        return dict(lifespan_months=months, essential_shortfall_usd=sum(p['shortfall_usd'] for p in essential),
            flexible_planned_usd=planned, flexible_paid_usd=paid, terminal_wealth_usd=wealth,
            details=dict(essential_periods=essential))
    return dict(path_outcomes=dict(worlds=dict(evaluation_date='2026-12-05'),paths=[
        dict(world_id=991,observation=observation(2,40,10,100,[
            dict(month=0,need_usd=100,shortfall_usd=2),dict(month=1,need_usd=1000,shortfall_usd=0)])),
        dict(world_id=992,observation=observation(0,0,0,300,[]))]))


def test_native_plan_uses_lived_years_and_pools_the_flexible_budget():
    result=summarize([row()],[991,992])
    assert result['ess']==50. # December's 2% shortfall is not diluted by January.
    assert result['flex']==25.
    assert result['flex_statistic']=='flexible_paid_over_planned_all_paths'
    assert result['terminal_wealth_usd']['p50']==200.
    assert result['paths']==2 and result['detail'] is None
    assert result['unavailable_details']==['gift_per_child','housing_choice_probabilities']


def test_native_plan_missing_detail_is_unavailable_not_zero_and_roster_is_complete():
    original=row()
    changed=deepcopy(original)
    changed['path_outcomes']['paths'][0]['observation']['details']['essential_periods']=None
    changed['path_outcomes']['paths'][0]['observation']['flexible_planned_usd']=0
    changed['path_outcomes']['paths'][0]['observation']['flexible_paid_usd']=0
    result=summarize([changed],[991,992])
    assert result['flex'] is None and result['ess'] is None
    for worlds in ([991],[992,991],[991,992,993]):
        with pytest.raises(ValueError,match='roster'): summarize([original],worlds)
