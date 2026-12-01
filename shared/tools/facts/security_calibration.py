#!/usr/bin/env python3
"""Exploratory company residual panel for the native household simulator.

No expected stock alpha or position bonus. Public constituent look-through is
shared with exposures.py. The native engine owns all simulation and tax logic.
"""
import argparse
from collections import defaultdict
from datetime import date
import hashlib
import json
from pathlib import Path
import numpy as np
from exposures import DEFAULT_CACHE, Identities, composition_inputs, atomic_write, cache_path
from tools import runtime
from trade_exposures import reported_positions

LIMITATIONS=[
    'Exploratory residual-risk calibration, not a validated forecast or an optimizer objective.',
    'Current held stocks are survivors; short histories and unobserved fund companies use a pooled residual prior. Delisting losses are not separately calibrated.',
    'Residual months are sampled independently of native market/lifecycle paths; crisis-dependent residual risk and changing correlations are not modeled.',
    'VT follows the declared native base equity return as a proxy assumption; verify that benchmark against the selected market deck. Sector/country betas and security-specific dividend taxes are not separately modeled.',
    'Fund compositions are held fixed within each simulation. Unmapped fund weight shares one conservative unresolved-company shock.',
    'Equity represented by VT or SYNTH_STOCKS receives no residual shock. Separately modeled whole-account funds retain their native return route; subsequent withdrawals and rebalancing still apply.',
    'Residual shocks occur after monthly consumption, before rebalancing and annual tax settlement. No administrative convenience value is added.',
]


def sha(raw):return hashlib.sha256(raw).hexdigest()


def balance_gross(gross,weights):
    """Positive projection: each company mean=1 and VT gross=1 every month.

    Prevents both invented arithmetic alpha and double counting benchmark risk.
    Inputs are copied. This adjustment changes sample covariance; it is part of
    the declared model, not a claim to recover historical realized returns.
    """
    x=np.array(gross,dtype=float,copy=True);w=np.asarray(weights,dtype=float)
    if not np.isfinite(x).all() or (x<=0).any() or (w<0).any() or abs(w.sum()-1)>1e-10:
        raise ValueError('Invalid gross panel or benchmark weights')
    for _ in range(2000):
        x/=x.mean(axis=1)[:,None]
        x/=(w@x)[None,:]
        if max(np.max(abs(x.mean(axis=1)-1)),np.max(abs(w@x-1)))<1e-12:return x
    raise ValueError('Zero-alpha benchmark projection did not converge')


def calibrate(plan_path,history_path,scale=1.0,today=None,*,fund_cache=DEFAULT_CACHE,composition_bundle=None):
    today=today or date.today()
    raw=history_path.read_bytes();history=json.loads(raw)
    if not 0<scale<=2:raise ValueError('Residual scale must be in (0,2]')
    age=(today-date.fromisoformat(history['checked_on'])).days
    if not 0<=age<=35:raise ValueError('Price history is stale; refresh monthly before scoring')
    prices=history['prices'];vt=prices['VT'];dates=sorted(vt)[-61:]
    if len(dates)!=61:raise ValueError('Need 61 completed monthly benchmark prices')
    market=np.diff(np.log([vt[d] for d in dates]));months=dates[1:]
    if (today-date.fromisoformat(months[-1])).days>65:raise ValueError('Historical panel lacks recent completed months')
    if composition_bundle is None:fund_cache=fund_cache or cache_path()
    sources=json.loads(runtime.private_file('MERRILLFRONT_FUND_SOURCES').read_text());policy_raw=runtime.private_file('MERRILLFRONT_EXPOSURE_POLICY').read_bytes()
    funds,receipts=composition_inputs(fund_cache,sources,json.loads(policy_raw),today,bundle=composition_bundle)
    warnings=[f"{s['symbol']}: {w}" for s in receipts for w in s['warnings']]
    if set(sources)-set(funds):raise ValueError('Missing constituent source; refresh exposures first')
    positions=reported_positions(plan_path)
    direct=[dict(name=p['description'],ticker=p['symbol'],cusip=p['cusip'],country=p['issuerCountryCode']) for rows in positions.values() for p in rows if p['subCategory'] in ('COMMON','REIT') and p['listingExchange']!='VALUE']
    ids=Identities([r for f in funds.values() for r in f['rows']]+direct)
    def identity(row):return ids.resolve(row)[0] or 'unresolved'
    weights={}
    for symbol,fund in funds.items():
        w=defaultdict(float)
        for row in fund['rows']:w[identity(row)]+=row['weight']
        w['unresolved']+=1-sum(w.values());weights[symbol]=dict(w)
    for row in direct:weights[row['ticker']]={identity(row):1.0}
    # Nontradable rights and unclassified equity remain exposed to the prior.
    for rows in positions.values():
        for p in rows:weights.setdefault(p['symbol'],{'unresolved':1.0})
    empirical={};measured=[];prior=[]
    design=np.column_stack((np.ones(len(market)),market))
    for row in sorted(direct,key=lambda r:r['ticker']):
        symbol=row['ticker'];series=prices.get(symbol,{})
        if all(d in series for d in dates):
            returns=np.diff(np.log([series[d] for d in dates]))
            residual=returns-design@np.linalg.lstsq(design,returns,rcond=None)[0]
            empirical.setdefault(identity(row),residual);measured.append(symbol)
        else:prior.append(symbol)
    if len(empirical)<20:raise ValueError('Insufficient measured issuers for residual prior')
    pool=np.array(list(empirical.values())).ravel();pool-=pool.mean()
    universe=sorted({i for w in weights.values() for i in w});latent=[]
    for ident in universe:
        residual=empirical.get(ident)
        if residual is None:
            rng=np.random.default_rng(int(sha(ident.encode())[:16],16))
            residual=rng.choice(pool,len(months),replace=True)
            residual=residual-residual.mean()
        latent.append(np.exp(residual*scale))
    index={i:j for j,i in enumerate(universe)}
    benchmark=np.array([weights['VT'].get(i,0) for i in universe])
    gross=balance_gross(latent,benchmark)
    securities={symbol:sum(weight*gross[index[i]] for i,weight in w.items()).tolist() for symbol,w in weights.items()}
    securities['VT']=[1.0]*len(months);securities['SYNTH_STOCKS']=[1.0]*len(months)
    direct_value=sum(p['value_usd'] for rows in positions.values() for p in rows if p['symbol'] in measured+prior)
    measured_value=sum(p['value_usd'] for rows in positions.values() for p in rows if p['symbol'] in measured)
    result=dict(schema_version=1,method='empirical-relative-gross-core-bootstrap-v2',calibrated_on=today.isoformat(),block_months=3,months=months,securities=securities,
        provenance=dict(history_sha256=sha(raw),history_checked_on=history['checked_on'],policy_sha256=sha(policy_raw),
            residual_scale=scale,measured_symbols=measured,prior_symbols=prior,measured_direct_fraction=measured_value/direct_value,
            issuer_count=len(universe),measured_issuer_count=len(empirical),sources=receipts,warnings=warnings,
            calibration='60 monthly log-return residuals against VT; shared observed columns; pooled independent prior for unobserved issuers; positive row/benchmark balancing; native core circular 3-month bootstrap with separate residual stream',limitations=LIMITATIONS))
    if composition_bundle is not None:
        result['provenance'].update(composition_id=composition_bundle['composition_id'],
                                    composition_bundle_id=composition_bundle['content_sha256'])
    return result


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--plan',type=Path,required=True)
    parser.add_argument('--history',type=Path,required=True)
    parser.add_argument('--fund-cache',type=Path,default=DEFAULT_CACHE,
                        help='Retained constituent cache; allows an isolated refresh without changing prior inputs')
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--scale',type=float,default=1)
    parser.add_argument('--composition-bundle',type=Path)
    args=parser.parse_args()
    bundle=json.loads(args.composition_bundle.read_text()) if args.composition_bundle else None
    result=calibrate(args.plan,args.history,args.scale,fund_cache=args.fund_cache,composition_bundle=bundle)
    args.output.parent.mkdir(parents=True,exist_ok=True)
    atomic_write(args.output,json.dumps(result,sort_keys=True,allow_nan=False).encode())
    print(json.dumps(dict(securities=len(result['securities']),coverage=result['provenance']['measured_direct_fraction'],warnings=result['provenance']['warnings'])))

if __name__=='__main__':main()
