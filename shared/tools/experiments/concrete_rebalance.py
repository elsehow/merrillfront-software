"""Decision-focused replay of retained household outcomes; no trading authority."""
import csv
import json
import math
from pathlib import Path
from statistics import NormalDist

from .goal_distributions import check_pair, load_sample, sha256

UNIT = 1_000_000.0


def indexed(rows, label):
    result = {}
    for row in rows:
        seed = row['seed']
        if type(seed) is not int or seed < 0 or seed in result:
            raise ValueError('invalid/duplicate seed in '+label)
        result[seed] = row
    return result


def load_phase(directory, arms, goals, expected_gamma, expected_rho):
    """Join native resources, native CSV, and per-path wealth by exact seed."""
    directory = Path(directory)
    raw = {}
    with (directory/'score.jsonl').open() as stream:
        for line in stream:
            row = json.loads(line)
            key = row['opening_trade']['id']
            if key in raw:
                raise ValueError('duplicate arm')
            raw[key] = row
    result, samples = {}, {}
    for arm in arms:
        row = raw[arm]
        sample = load_sample(directory/f'scores.{arm}.csv', goals)
        samples[arm] = sample
        if row['opening_trade'] != sample.receipt['decision']['opening_trade']:
            raise ValueError('opening intervention differs from CSV receipt')
        if [g['id'] for g in row['goal_scorecard']] != goals:
            raise ValueError('goal order changed')
        resources = row['household_resources']
        params = sample.receipt['decision']['params']
        if (resources['framework'] != 'household-resource-ce-v1' or
            resources['scope'] != 'fixed_rent_reference_discounted_spending_plus_post_tax_estate' or
            resources['gamma'] != expected_gamma or resources['time_preference'] != expected_rho or
            params['gamma'] != expected_gamma or params['time_preference'] != expected_rho):
            raise ValueError('unsupported resource definition or preference mismatch')
        observations = indexed(resources['paths'], 'resources')
        wealth = indexed(row['per_path'], 'wealth')
        with (directory/f'scores.{arm}.csv').open() as f:
            csv_wealth = {int(r['seed']):float(r['terminal_wealth']) for r in csv.DictReader(f)}
        if set(observations) != set(sample.seeds) or set(wealth) != set(sample.seeds):
            raise ValueError('resource/wealth seeds differ from native scores')
        paths = []
        for i, seed in enumerate(sample.seeds):
            o, w = observations[seed]['observation'], wealth[seed]
            if (tuple(o['goal_scores']) != sample.vectors[i] or
                o['essential_shortfall_usd'] != sample.essentials[i] or
                w['essential_shortfall'] != sample.essentials[i] or
                o['lifespan_months'] != sample.lifespans[i] or w['lifespan_months'] != sample.lifespans[i] or
                w['terminal_wealth'] != csv_wealth[seed]):
                raise ValueError('raw outcomes do not reproduce retained CSV')
            funded = o['goal_funded_usd']
            if len(funded) != len(goals) or any(not math.isfinite(v) or v < 0 for v in funded):
                raise ValueError('invalid funded-dollar vector')
            estate = w['terminal_wealth'] * math.exp(-expected_rho*w['lifespan_months']/12)
            spend = o['resources_usd'] - estate
            if not all(math.isfinite(v) for v in (estate, spend)) or estate < 0 or spend <= 0:
                raise ValueError('resource decomposition outside positive rent-reference domain')
            paths.append(dict(seed=seed, spending_pv=spend, estate_pv=estate,
                              resources=o['resources_usd'], funded=funded, scores=o['goal_scores'],
                              essentials=o['essential_shortfall_usd'], lifespan=w['lifespan_months']))
        result[arm] = paths
    first = samples[arms[0]]
    for sample in samples.values():
        check_pair(sample, first)
    return result, first.receipt


def marked_sales(candidate, lots):
    result, seen = {}, set()
    for sale in candidate['sales']:
        i, fraction = sale['lot'], sale['fraction']
        if type(i) is not int or i < 0 or i >= len(lots) or i in seen or not 0 < fraction <= 1:
            raise ValueError('invalid/duplicate lot selection')
        seen.add(i)
        lot = lots[i]
        if not math.isfinite(lot['value_usd']) or lot['value_usd'] < 0:
            raise ValueError('invalid marked lot value')
        result.setdefault(lot['symbol'], []).append(lot['value_usd'] * fraction)
    return {symbol:math.fsum(values) for symbol, values in result.items()}


def verify_trade_pair(request, reference='baseline', candidate='lot_initial_1_us_basis'):
    by_id = {x['id']:x for x in request['candidates']}
    if len(by_id) != len(request['candidates']):
        raise ValueError('duplicate basket')
    a,b = by_id[reference],by_id[candidate]
    if a['buys'] != b['buys'] or a['fees_usd'] != b['fees_usd'] or a.get('cash_topup_usd',0) != 0 or b.get('cash_topup_usd',0) != 0:
        raise ValueError('not a same-purchase, same-fee, no-topup lot comparison')
    aa,bb = marked_sales(a,request['lots']),marked_sales(b,request['lots'])
    differences = {key:bb.get(key,0)-aa.get(key,0) for key in aa.keys()|bb.keys()}
    if max(map(abs,differences.values()),default=0) > .01:
        raise ValueError('opening security sales differ by more than one cent')
    return dict(reference=reference,candidate=candidate,account=request['account'],as_of=request['as_of'],
                buys=a['buys'],fees_usd=a['fees_usd'],reference_lots=len(a['sales']),candidate_lots=len(b['sales']),
                sold_usd=math.fsum(aa.values()),sales_by_symbol=aa,largest_security_difference_usd=max(map(abs,differences.values()),default=0))


def utility(x, gamma):
    if not math.isfinite(x) or x <= 0 or not math.isfinite(gamma) or gamma < 0:
        raise ValueError('positive resources and nonnegative finite RRA required')
    return math.log(x) if gamma == 1 else x**(1-gamma)/(1-gamma)


def utility_delta(a, b, gamma):
    """Stable U(b)-U(a); do not subtract two nearly equal utility levels."""
    utility(a,gamma); utility(b,gamma)
    logratio = math.log1p((b-a)/a)
    return logratio if gamma == 1 else a**(1-gamma)*math.expm1((1-gamma)*logratio)/(1-gamma)


def resources(path, estate_weight):
    if not math.isfinite(estate_weight) or estate_weight < 0:
        raise ValueError('nonnegative finite estate weight required')
    return (path['spending_pv'] + estate_weight*path['estate_pv'])/UNIT


def comparison(a,b,gamma,estate_weight,alpha=.05):
    if len(a) != len(b) or len(a)<2 or [p['seed'] for p in a] != [p['seed'] for p in b]:
        raise ValueError('paired paths required')
    if not 0 < alpha < 1:
        raise ValueError('invalid descriptive interval level')
    aa,bb = [resources(p,estate_weight) for p in a],[resources(p,estate_weight) for p in b]
    ua = [utility(v,gamma) for v in aa]
    ds = [utility_delta(x,y,gamma) for x,y in zip(aa,bb)]
    ma,md = math.fsum(ua)/len(a),math.fsum(ds)/len(a)
    ce = math.exp(ma) if gamma==1 else ((1-gamma)*ma)**(1/(1-gamma))
    rel = math.expm1(md) if gamma==1 else math.expm1(math.log1p((1-gamma)*md/ce**(1-gamma))/(1-gamma))
    delta_ce = UNIT*ce*rel
    coef = UNIT*ce**gamma
    coef_delta = coef*math.expm1(gamma*math.log1p(rel))
    influence = [(coef+coef_delta)*(d-md)+coef_delta*(u-ma) for d,u in zip(ds,ua)]
    se = math.sqrt(math.fsum(v*v for v in influence)/(len(a)*(len(a)-1)))
    z = NormalDist().inv_cdf(1-alpha/2)
    low,high = delta_ce-z*se,delta_ce+z*se
    return dict(estate_weight=estate_weight,gamma=gamma,paths=len(a),reference_ce_usd=UNIT*ce,
                delta_ce_usd=delta_ce,paired_se_ce_usd=se,descriptive_interval_ce_usd=[low,high],alpha=alpha,
                mean_delta_utility=md,reference_better_on_sample=md<0,
                interval_sign='negative' if high<0 else 'positive' if low>0 else 'unresolved',
                interpretation='Paired delta-method normal interval on previously examined paths. Approximate fixed-analysis sampling description, not new confirmation, rare-tail protection, or model-error coverage.')


def continuous_sign(a,b,gamma,lower=0.,upper=10.,max_cells=4096,bonus_bounds=None):
    """Cover a continuous estate-weight range with analytic derivative bounds.

    For d = U(sc+w*ec)-U(sa+w*ea),
    |d'| <= |ec-ea|*m^-gamma + gamma*ea*max|rc-ra|*m^(-gamma-1).
    m is the smallest resource level over the interval and both arms. Average
    these bounds, then bound the mean at the midpoint +/- L*halfwidth.
    This bounds empirical preference sensitivity, NOT MC uncertainty. Floating
    evaluation is padded; it is not formally rounded interval arithmetic.
    """
    if (len(a)!=len(b) or not a or [p['seed'] for p in a]!=[p['seed'] for p in b] or
        not all(math.isfinite(v) for v in (lower,upper,gamma)) or lower<0 or upper<=lower or gamma<0 or
        type(max_cells) is not int or max_cells<1):
        raise ValueError('invalid continuous sensitivity inputs')
    values = [(x['spending_pv']/UNIT,x['estate_pv']/UNIT,y['spending_pv']/UNIT,y['estate_pv']/UNIT) for x,y in zip(a,b)]
    pending, cells = [(lower,upper)], []
    while pending:
        lo,hi = pending.pop(); mid=(lo+hi)/2
        bounds, deltas = [],[]
        for sa,ea,sb,eb in values:
            minimum=min(sa+lo*ea,sb+lo*eb)
            if minimum<=0 or min(ea,eb)<0:
                raise ValueError('positive spending, nonnegative estate required')
            dr=max(abs(sb-sa+lo*(eb-ea)),abs(sb-sa+hi*(eb-ea)))
            bounds.append(abs(eb-ea)*minimum**(-gamma)+gamma*ea*dr*minimum**(-gamma-1))
            deltas.append(utility_delta(sa+mid*ea,sb+mid*eb,gamma))
        mean=math.fsum(deltas)/len(values)
        radius=math.fsum(bounds)/len(values)*(hi-lo)/2 + 1e-12
        bonus_lo,bonus_hi=bonus_bounds if bonus_bounds is not None else (0.,0.)
        sign='negative' if mean+radius+bonus_hi<0 else 'positive' if mean-radius+bonus_lo>0 else 'unresolved'
        if sign=='unresolved' and len(cells)+len(pending)+2<=max_cells and hi-lo>1e-8:
            pending.extend(((mid,hi),(lo,mid)))
        else:
            cells.append(dict(lower=lo,upper=hi,mean_delta_bounds=[mean-radius,mean+radius],sign=sign))
    return dict(range=[lower,upper],cells=sorted(cells,key=lambda c:c['lower']),
                all_negative=all(c['sign']=='negative' for c in cells),all_positive=all(c['sign']=='positive' for c in cells),
                interpretation='Continuous empirical sensitivity bound within the declared family; floating-point evaluation with 1e-12 utility padding, not formal interval arithmetic or population confidence.')


def goal_diagnostics(a,b,goals):
    results=[]
    for i,key in enumerate(goals):
        ds=[y['scores'][i]-x['scores'][i] for x,y in zip(a,b)]
        df=[y['funded'][i]-x['funded'][i] for x,y in zip(a,b)]
        results.append(dict(id=key,mean_score_delta=math.fsum(ds)/len(a),
                            mean_funded_delta_usd=math.fsum(df)/len(a),min_funded_delta_usd=min(df),max_funded_delta_usd=max(df),
                            paths_funded_lower_over_cent=sum(v<-.01 for v in df),paths_funded_higher_over_cent=sum(v>.01 for v in df),
                            mean_reference_score=math.fsum(x['scores'][i] for x in a)/len(a),
                            full_score_gained=sum(x['scores'][i]<1 and y['scores'][i]==1 for x,y in zip(a,b)),
                            full_score_lost=sum(x['scores'][i]==1 and y['scores'][i]<1 for x,y in zip(a,b))))
    return results


def goal_bonus_bound(a,b,goals):
    """Bound nonnegative native-score and pair-product bonuses, total <=100.

    U_total = U(resources/1m) + sum(k_i * native_score_i), k_i>=0,
    sum(k_i)<=100. This is a separate, explicit additive hypothesis, not a
    validated dollar conversion or a claim about arbitrary nonlinear goals.
    A +/-1e-10 per-arm score perturbation is a numerical stress, not a JND.
    """
    if not a or len(a)!=len(b) or [p['seed'] for p in a]!=[p['seed'] for p in b] or not goals:
        raise ValueError('paired goal vectors required')
    if any(len(p['scores'])!=len(goals) or any(not math.isfinite(x) or not 0<=x<=1 for x in p['scores']) for p in a+b):
        raise ValueError('invalid native goal vector')
    features = {}
    for i,key in enumerate(goals):
        features[key] = dict(mean_delta=math.fsum(y['scores'][i]-x['scores'][i] for x,y in zip(a,b))/len(a), numerical_stress=2e-10)
        for j in range(i):
            delta=math.fsum(y['scores'][i]*y['scores'][j]-x['scores'][i]*x['scores'][j] for x,y in zip(a,b))/len(a)
            features[goals[j]+' * '+key] = dict(mean_delta=delta,numerical_stress=4e-10+2e-20)
    return dict(budget=100.,max_mean_bonus_delta=100*max(0.,max(v['mean_delta'] for v in features.values())),
                max_mean_bonus_delta_with_score_stress=100*max(0.,max(v['mean_delta']+v['numerical_stress'] for v in features.values())),
                feature_deltas=features,
                interpretation='Linear-simplex bound on mean native scores and every pair product. Nonnegative coefficients sum to at most 100 utility units. Budget and feature semantics are unelicited. No guarantee for arbitrary interactions, timing, or failure depth. Score perturbation is numerical sensitivity, not indifference.')


def contextual_goals(plan_view, goals):
    entries = []
    for entry in plan_view['ladder']:
        entries.extend(entry['children'] if entry['kind']=='group' else [entry])
    by_id={e['id']:e for e in entries}
    if any(g not in by_id for g in goals):
        raise ValueError('missing authored goal context')
    return [{k:v for k,v in by_id[g].items() if k in ('id','priority','label','description','unit','unit_label','start_year','end_year','components','assumptions')}
            for g in goals]
