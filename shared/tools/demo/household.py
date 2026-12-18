"""Invented, deliberately small scenarios for staging-contract tests.

Round budgets and arbitrary dates exercise the schema; they are neither a
household calibration nor financial advice. No source plan is read.
"""
import copy
from pathlib import Path
import yaml


def create(root, monkeypatch):
    root.mkdir(parents=True,exist_ok=True)
    cohort=[dict(birth_year=2036,sex='female'),dict(birth_year=2038,sex='male')]
    def expense(name,amount,start=2034,end=2070):
        return dict(name=name,amount_per_yr=amount,start_year=start,end_year=end,
                    currency='usd',real_growth_rate=.01)
    def goal(name,priority,lines=None,children=None):
        binding=dict(lines=lines) if lines is not None else dict(per_child_lines=children)
        return dict(id=name,priority=priority,binds=[binding])
    spec=dict(beds=2,type='condo',city='example',niceness_percentile=50)
    tiers=[dict(rent_spec=copy.deepcopy(spec),buy_spec=copy.deepcopy(spec),priority=10+i,
                window_start_year=2039,window_end_year=2039) for i in range(3)]
    source=dict(evaluation_date='2034-01-01',tax='proportional',
        members=[dict(name='example_adult',birth_year=2001,sex='female')],
        income=[dict(expense('example_salary',48000),member='example_adult',tax_character='employment_salary')],
        expenses=dict(essential=[expense('basics',12000)],flexible=[expense('luxe_essentials',1200),
            expense('family_trip_domestic',500),expense('family_trip_intl_a',900),
            expense('empty_nest_travel',1500,start=2059)]),
        children=dict(cohort=cohort,template='children.yaml'),
        uncertainty=[dict(facet='family_size',target=dict(children='cohort'),alternatives=[cohort[:1]])],
        goals=[goal('luxe',1,['luxe_essentials']),goal('travel',2,['family_trip_domestic','family_trip_intl_a']),
               goal('early_childhood',3,children=['care']),goal('schooling',4,children=['lessons']),
               goal('child_gift_base',5,children=['gift_base_premium']),
               goal('child_gift_stretch',6,children=['gift_stretch_premium']),
               goal('empty_nest_travel',7,['empty_nest_travel'])],
        housing_needs=[dict(phase='current',start_year=2034,end_year=2038,spec=copy.deepcopy(spec)),
            dict(phase='family',start_year=2039,end_year=2058,spec=copy.deepcopy(spec),flex_tiers=tiers),
            dict(phase='empty_nest',start_year=2059,end_year=2070,spec=copy.deepcopy(spec))])
    streams=[dict(name=name,tier=tier,amount_per_yr=amount,start_age=start,end_age=end,currency='usd')
        for name,tier,amount,start,end in [('care','flexible',4000,0,4),('lessons','flexible',1000,5,17),
            ('gift_base_premium','flexible',2000,30,30),('gift_stretch_premium','flexible',3000,30,30)]]
    (root/'children.yaml').write_text(yaml.safe_dump(dict(streams=streams)))
    plan=root/'plan.yaml';plan.write_text(yaml.safe_dump(source,sort_keys=False))
    lifecycle=root/'lifecycle.yaml';lifecycle.write_text('career_start_age: 22\ngift_per_donor_per_recipient_real: 0\n')
    monkeypatch.setenv('MERRILLFRONT_DESCENDANT_TEMPLATE',str(lifecycle))
    return plan,source
