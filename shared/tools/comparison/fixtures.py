"""Explicit synthetic examples; never human observations or household defaults."""
from .contract import DETAILS, digest, seal


def family(budget=0,estate_range=(0,10),probes=(0,1,10),features=None):
    return dict(schema_version=1,kind='resource_and_goal_bonus_v1',gamma=.79,
                rra_source='Synthetic fixture parameter; callers must supply their actual provenance.',
                assumptions='Diagnostic CRRA over spending plus weighted estate, with optional bounded native-score and pair-product bonuses. Unelicited mappings.',
                estate_weight_range=list(estate_range),sampling_probes=list(probes),goal_bonus_budget=budget,
                features=(['score','pair_product'] if budget else []) if features is None else features,
                score_numeric_stress=1e-10,alpha=.05,max_cells=128,
                essential_rule='diagnostic_only',required_details=[])


def packet(a,b):
    """Rows are (spending PV, estate PV, tuple of goal scores)."""
    goals=[dict(id=f'g{i}',label=f'Synthetic goal {i}',score_definition='synthetic benefit fraction') for i in range(len(a[0][2]))]
    bindings={k:digest(k) for k in ('engine','household','worlds','scoring','accounting')}
    arms=[]
    for key,rows in (('a',a),('b',b)):
        worlds=[dict(world_id=i,lifespan_months=12,spending_pv_usd=s,estate_pv_usd=e,essential_shortfall_usd=0,
                     goal_scores={g['id']:v for g,v in zip(goals,scores)},goal_funded_usd={g['id']:100*v for g,v in zip(goals,scores)},
                     details={k:None for k in DETAILS}) for i,(s,e,scores) in enumerate(rows)]
        arms.append(dict(id=key,label='Synthetic '+key,provenance=dict(bindings,decision=digest(key),source=digest(rows)),outcomes=worlds))
    return seal(dict(schema_version=1,kind='paired_plan_outcomes',sample_status='synthetic',
                     accounting=dict(numeraire='real_usd',discount_rate=.01,resource_definition='discounted_consumption_gifts_plus_post_tax_estate_v1',scope='synthetic'),
                     goals=goals,arms=arms))


def examples():
    base=[(1e6,1e6,(.5,.5))]*64
    result={
        'stable_gain':(packet(base,[(1.1e6,1e6,(.5,.5))]*64),family()),
        'spending_estate_tradeoff':(packet(base,[(1.1e6,.9e6,(.5,.5))]*64),family()),
        'goal_resource_tradeoff':(packet([(1e6,0,(1.,))]*64,[(1.1e6,0,(0.,))]*64),family(1,(0,0),(0,),['score'])),
        'joint_goal_tradeoff':(packet([(1.1e6,0,(1.,0.)),(1.1e6,0,(0.,1.))]*64,
                                       [(1e6,0,(1.,1.)),(1e6,0,(0.,0.))]*64),family(1,(0,0),(0,))),
        'noisy_gain':(packet(base,[(1.2e6+1,1e6,(.5,.5)),(.8e6+1,1e6,(.5,.5))]*32),family()),
        'identical_sample':(packet(base,base),family()),
    }
    f=family();f['required_details']=['goal_periods']
    result['missing_timing']=(packet(base,base),f)
    return result
