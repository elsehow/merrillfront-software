"""Three-state comparison, with separate preference and sampling diagnostics."""
import math
import json
from statistics import NormalDist

from tools.experiments.concrete_rebalance import continuous_sign, resources, utility_delta
from .contract import DETAILS, digest, finite, pair


def validate_family(f):
    if f.get('schema_version')!=1 or f.get('kind')!='resource_and_goal_bonus_v1':
        raise ValueError('unsupported preference family')
    for k in ('gamma','goal_bonus_budget','score_numeric_stress'):
        finite(f[k],k)
    if not f.get('rra_source') or not f.get('assumptions'):
        raise ValueError('RRA provenance and mapping assumptions required')
    weights=f['estate_weight_range']
    if len(weights)!=2:
        raise ValueError('estate range requires two endpoints')
    for w in weights:finite(w,'estate weight')
    if weights[0]>weights[1]:raise ValueError('reversed estate range')
    probes=f['sampling_probes']
    if not probes or len(set(probes))!=len(probes) or any(type(w) not in (int,float) or not math.isfinite(w) or not weights[0]<=w<=weights[1] for w in probes) or not set(weights).issubset(probes):
        raise ValueError('fixed sampling probes must include the range endpoints')
    if f['features'] not in ([],['score'],['score','pair_product']):
        raise ValueError('unsupported goal features')
    if f['goal_bonus_budget']>0 and not f['features']:
        raise ValueError('nonzero goal budget needs goal features')
    if type(f['alpha']) not in (int,float) or not 0<f['alpha']<1:
        raise ValueError('invalid sampling error budget')
    if type(f['max_cells']) is not int or not 1<=f['max_cells']<=4096:
        raise ValueError('invalid continuous-cell budget')
    if f['essential_rule'] not in ('diagnostic_only','sampled_no_worsening'):
        raise ValueError('explicit essential treatment required')
    if len(set(f['required_details']))!=len(f['required_details']) or any(k not in DETAILS for k in f['required_details']):
        raise ValueError('unknown required detail capability')


def features(a,b,ids,kinds,epsilon):
    rows=[]
    if 'score' in kinds:
        for key in ids:
            rows.append(dict(id='score:'+key,goals=[key],stress=2*epsilon,
                             deltas=[y['goal_scores'][key]-x['goal_scores'][key] for x,y in zip(a,b)]))
    if 'pair_product' in kinds:
        for i,key in enumerate(ids):
            for other in ids[:i]:
                rows.append(dict(id='pair:'+json.dumps([other,key],separators=(',',':')),goals=[other,key],stress=4*epsilon+2*epsilon**2,
                                 deltas=[y['goal_scores'][key]*y['goal_scores'][other]-x['goal_scores'][key]*x['goal_scores'][other] for x,y in zip(a,b)]))
    return rows


def compare(packet,reference,candidate,family):
    """Return a diagnostic result; malformed/unbound inputs fail closed."""
    result=dict(schema_version=1,reference=reference,candidate=candidate,status='insufficient_evidence',
                preferred=None,reasons=[],execution_authority=False,next_step='resolve_the_reported_evidence_gap',
                scope='Conditional model comparison. Empirical continuous-family bounds plus approximate intervals at fixed preference probes; no population-uniform preference guarantee or model validation.')
    try:
        validate_family(family)
        a,b,ids=pair(packet,reference,candidate)
        result.update(packet_sha256=packet['content_sha256'],family_sha256=digest(family),sample_status=packet['sample_status'],paths=len(a))
        if len(a)<2:raise ValueError('at least two paired worlds required')
        missing=set()
        for p in a+b:
            for key in ('spending_pv_usd','estate_pv_usd','essential_shortfall_usd'):
                if p[key] is None:missing.add(key)
            if family['goal_bonus_budget'] and family['features'] and p['goal_scores'] is None:missing.add('goal_scores')
            for key in family['required_details']:
                if p['details'][key] is None:missing.add(key)
        result['missing_capabilities']=sorted(missing)
        if missing:
            result['reasons']=['missing_required_outcomes'];return result
        if any(p['spending_pv_usd']<=0 for p in a+b):
            raise ValueError('current family requires positive spending PV; no invented zero-resource floor')
        diagnostics=dict(candidate_essential_worsening_paths=sum(y['essential_shortfall_usd']>x['essential_shortfall_usd']+.01 for x,y in zip(a,b)),
                         reference_essential_breach_paths=sum(x['essential_shortfall_usd']>.01 for x in a),
                         candidate_essential_breach_paths=sum(y['essential_shortfall_usd']>.01 for y in b),
                         missing_goal_funded_dollars=any(p['goal_funded_usd'] is None for p in a+b),
                         missing_details=sorted(k for k in DETAILS if any(p['details'][k] is None for p in a+b)))
        result['diagnostics']=diagnostics
        diagnostics['mean_spending_pv_delta_usd']=math.fsum(y['spending_pv_usd']-x['spending_pv_usd'] for x,y in zip(a,b))/len(a)
        diagnostics['mean_estate_pv_delta_usd']=math.fsum(y['estate_pv_usd']-x['estate_pv_usd'] for x,y in zip(a,b))/len(a)
        diagnostics['goals']={}
        for key in ids:
            scores=None if any(p['goal_scores'] is None for p in a+b) else [y['goal_scores'][key]-x['goal_scores'][key] for x,y in zip(a,b)]
            funded=None if diagnostics['missing_goal_funded_dollars'] else [y['goal_funded_usd'][key]-x['goal_funded_usd'][key] for x,y in zip(a,b)]
            diagnostics['goals'][key]=dict(mean_score_delta=None if scores is None else math.fsum(scores)/len(a),
                                           mean_funded_delta_usd=None if funded is None else math.fsum(funded)/len(a),
                                           funded_lower_paths_over_cent=None if funded is None else sum(d<-.01 for d in funded))
        if family['essential_rule']=='sampled_no_worsening' and diagnostics['candidate_essential_worsening_paths']:
            result['reasons']=['declared_essential_constraint_failed'];return result
        aa=[dict(seed=p['world_id'],spending_pv=p['spending_pv_usd'],estate_pv=p['estate_pv_usd']) for p in a]
        bb=[dict(seed=p['world_id'],spending_pv=p['spending_pv_usd'],estate_pv=p['estate_pv_usd']) for p in b]
        fs=features(a,b,ids,family['features'],family['score_numeric_stress']) if family['goal_bonus_budget'] else []
        for f in fs:f['mean']=math.fsum(f['deltas'])/len(a)
        budget=family['goal_bonus_budget']
        bonus_lo=budget*min([0.]+[f['mean']-f['stress'] for f in fs])
        bonus_hi=budget*max([0.]+[f['mean']+f['stress'] for f in fs])
        lo,hi=family['estate_weight_range'];gamma=family['gamma']
        if lo==hi:
            mean=math.fsum(utility_delta(resources(x,lo),resources(y,lo),gamma) for x,y in zip(aa,bb))/len(a)
            curve=dict(cells=[dict(lower=lo,upper=hi,mean_delta_bounds=[mean-1e-12,mean+1e-12])])
        else:
            curve=continuous_sign(aa,bb,gamma,lo,hi,family['max_cells'],bonus_bounds=(bonus_lo,bonus_hi))
        for c in curve['cells']:
            c['family_delta_bounds']=[c['mean_delta_bounds'][0]+bonus_lo,c['mean_delta_bounds'][1]+bonus_hi]
        stable_positive=all(c['family_delta_bounds'][0]>0 for c in curve['cells'])
        stable_negative=all(c['family_delta_bounds'][1]<0 for c in curve['cells'])
        result['empirical_preference']=dict(stable_direction='candidate' if stable_positive else 'reference' if stable_negative else None,
                                           cells=curve['cells'],bonus_bounds=[bonus_lo,bonus_hi],
                                           feature_count=len(fs),feature_mean_deltas={f['id']:f['mean'] for f in fs})
        # Vertices of the coefficient simplex, at a fixed declared estate grid.
        # All probes are evaluated and multiplicity-adjusted before choosing
        # witnesses. These are NOT intervals over the continuous estate range.
        count=len(family['sampling_probes'])*(1+len(fs))
        alpha=family['alpha']/count
        z=NormalDist().inv_cdf(1-alpha/2)
        probes=[]
        for w in family['sampling_probes']:
            ds=[utility_delta(resources(x,w),resources(y,w),gamma) for x,y in zip(aa,bb)]
            for f in [None]+fs:
                values=ds if f is None else [d+budget*x for d,x in zip(ds,f['deltas'])]
                mean=math.fsum(values)/len(a)
                se=math.sqrt(math.fsum((x-mean)**2 for x in values)/(len(a)*(len(a)-1)))
                stress=1e-12+(0 if f is None else budget*f['stress'])
                lower,upper=mean-z*se-stress,mean+z*se+stress
                probes.append(dict(estate_weight=w,bonus_feature=None if f is None else f['id'],bonus_goals=[] if f is None else f['goals'],bonus_coefficient=0 if f is None else budget,
                                   mean_delta_utility=mean,paired_se=se,interval=[lower,upper],
                                   sign='candidate' if lower>0 else 'reference' if upper<0 else 'unresolved'))
        result['sampling']=dict(method='paired_normal_bonferroni_fixed_probes',alpha_total=family['alpha'],alpha_per_probe=alpha,
                                probes=probes,scope='Approximate finite-probe sampling description, not fresh evidence on previously examined data or simultaneous coverage of the continuous preference family.')
        signs={p['sign'] for p in probes}
        if {'candidate','reference'}.issubset(signs):
            result['status']='preference_dependent_tradeoff'
            result['witnesses']={sign:next(p for p in probes if p['sign']==sign) for sign in ('reference','candidate')}
            result['reasons']=['opposite_rankings_at_supported_fixed_preference_probes']
        elif (stable_positive and signs=={'candidate'}) or (stable_negative and signs=={'reference'}):
            result['status']='stable_preference'
            result['preferred']=candidate if stable_positive else reference
            result['reasons']=['continuous_empirical_family_agreement_and_consistent_fixed_probe_intervals']
        else:
            if not stable_positive and not stable_negative:result['reasons'].append('continuous_preference_family_not_resolved')
            if 'unresolved' in signs:result['reasons'].append('sampling_or_numerical_uncertainty_at_fixed_probes')
            if not result['reasons']:result['reasons'].append('empirical_and_sampling_diagnostics_disagree')
        result['next_step']=('ask_about_the_witness_tradeoff' if result['status']=='preference_dependent_tradeoff' else
                             'validate_model_and_fresh_outcomes' if result['status']=='stable_preference' else 'resolve_the_reported_evidence_gap')
        return result
    except (ValueError,KeyError,TypeError,AttributeError,IndexError,OverflowError,ZeroDivisionError) as e:
        result['reasons']=['invalid_or_incompatible_input'];result['error']=str(e)
        return result
