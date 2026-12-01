"""Invented, deliberately small scenarios for staging-contract tests.

Round budgets and arbitrary dates exercise the schema; they are neither a
household calibration nor financial advice. No source plan is read.
"""
import copy
import json
from pathlib import Path
import yaml


def create(root, monkeypatch):
    root.mkdir(parents=True,exist_ok=True)
    model=dict(salary_stream='example_salary',salary_end_min=2034,salary_end_max=2090,
        cost_calendar_end=2070,housing_move_year=2039,rent_location='Example district',
        purchase_location='Example district',
        family_spending=dict(adults=2,leave_age=21,
            scalable_shares=dict(luxe_essentials=.25,family_trip_domestic=.4,family_trip_intl_a=.6),
            lifestyle_age_weights=[[5,.2],[12,.6],[21,1]],travel_age_weights=[[5,.3],[21,1]],
            assumptions=['Invented scaling for the test.']),
        limitations=dict(additional_children='Invented leave assumption.',large_condo='Invented housing limitation.'))
    recipe=dict(preferences_confirmed=False,max_cut_probability=None,gifts='full',
        spending_start_year=2035,spending_end_year=2090,child_counts=[1,2],children_per_bedroom=1,
        stock_percentages=[],extra_monthly_cad=[0],search_seeds=[],validation_seeds=[],
        gift_timing='youngest_30_equal',family_spending='age_scaled',housing_move_year=2039,
        housing_outcomes=None,lives=[dict(id='earlier',title='Earlier retirement',salary_end_year=2038,home='rent'),
                                   dict(id='later',title='Later retirement',salary_end_year=2046,home='condo')])
    cohort=[dict(birth_year=2036,sex='female'),dict(birth_year=2038,sex='male')]
    def expense(name,amount,start=2034,end=2070):
        return dict(name=name,amount_per_yr=amount,start_year=start,end_year=end,
                    currency='usd',real_growth_rate=.01)
    def goal(name,priority,lines=None,children=None):
        binding=dict(lines=lines) if lines is not None else dict(per_child_lines=children)
        return dict(id=name,priority=priority,jnd=.05,unit=dict(kind='fraction_of_cost_funded'),binds=[binding])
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
    for key,value in [('MERRILLFRONT_LIFE_MODEL',model),('MERRILLFRONT_PLANNING_RECIPE',recipe),('MERRILLFRONT_CAPACITY_RECIPE',recipe)]:
        path=root/(key+'.json');path.write_text(json.dumps(value));monkeypatch.setenv(key,str(path))
    monkeypatch.setenv('MERRILLFRONT_DESCENDANT_TEMPLATE',str(lifecycle))
    return plan,source,recipe,model
