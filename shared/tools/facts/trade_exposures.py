"""Project exact opening trades through canonical household look-through."""
import copy
from collections import defaultdict
from pathlib import Path
import yaml
from opening import PlanLoader
from flex import security_positions
from exposures import aggregate


def reported_positions(plan_path):
    plan=yaml.load(Path(plan_path).read_text(),Loader=PlanLoader)
    positions={}
    for account in plan['accounts']:
        if account.get('lots_file'):
            path=Path(plan_path).parent/account['lots_file']
            _,positions[account['name']]=security_positions(path.with_name(path.name.replace('.positions.csv','.activity.json')))
    return positions


def compare(native, positions, request, funds, policy):
    """Native scorer validates lot bases; this adapter reconciles marked dollars."""
    accounts=copy.deepcopy(native['accounts']);positions=copy.deepcopy(positions)
    account=next(a for a in accounts if a['name']==request['account'])
    metadata={p['symbol']:p for p in positions[account['name']]}
    values=defaultdict(float)
    for lot in request['lots']:values[lot['symbol']]+=lot['value_usd']
    if set(values)!=set(metadata):raise ValueError('Trade request securities differ from verified report')
    classes=account['security_classes']
    def update(values,cash):
        ps=[]
        for symbol,value in values.items():
            if value < -0.02:raise ValueError('Negative post-trade holding')
            if value<=0:continue
            if symbol not in classes:raise ValueError('Missing native classification for '+symbol)
            row=copy.deepcopy(metadata.get(symbol,dict(symbol=symbol,description=symbol,cusip='',issuerCountryCode='',subCategory='ETF',listingExchange='')))
            row['value_usd']=value;ps.append(row)
        account['equity_usd']=sum(p['value_usd'] for p in ps if classes[p['symbol']]!='Bond')
        account['bond_usd']=sum(p['value_usd'] for p in ps if classes[p['symbol']]=='Bond')
        account['cash_usd']=cash
        account['balance_usd']=account['equity_usd']+account['bond_usd']+cash
        positions[account['name']]=ps
        return aggregate(accounts,positions,funds,policy)
    before=update(values,request['cash_usd']);candidates={}
    for candidate in request['candidates']:
        after_values=values.copy();cash=request['cash_usd']-candidate['fees_usd'];seen=set()
        for sale in candidate['sales']:
            i=sale['lot'];f=sale['fraction']
            if i in seen or not 0<f<=1:raise ValueError('Invalid or duplicate sale')
            seen.add(i);lot=request['lots'][i];amount=lot['value_usd']*f
            after_values[lot['symbol']]-=amount;cash+=amount
        for buy in candidate['buys']:
            after_values[buy['symbol']]+=buy['value_usd'];cash-=buy['value_usd']
        after=update(after_values,cash)
        if abs(before['balance_usd']-after['balance_usd']-candidate['fees_usd'])>.02:raise ValueError('Trade exposure cash conservation failed')
        b={c['id']:c for c in before['companies']};a={c['id']:c for c in after['companies']}
        changes=[dict(id=i,name=(a.get(i) or b[i])['name'],before_usd=b.get(i,{}).get('total_usd',0),after_usd=a.get(i,{}).get('total_usd',0)) for i in b.keys()|a.keys()]
        changes.sort(key=lambda c:-abs(c['after_usd']-c['before_usd']))
        candidates[candidate['id']]=dict(changes=changes[:12],equity_before_usd=before['equity_usd'],equity_after_usd=after['equity_usd'],unresolved_before_usd=before['unresolved_usd'],unresolved_after_usd=after['unresolved_usd'],fees_usd=candidate['fees_usd'],positions_before=len(values),positions_after=sum(v>0.01 for v in after_values.values()))
    return dict(schema_version=1,candidates=candidates,assumed_equity_usd=before['assumed_equity_usd'])


def main():
    import argparse,json,sys
    from datetime import date
    from exposures import cache_path,composition_inputs
    from tools import runtime
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--plan',type=Path,required=True)
    parser.add_argument('--trades',type=Path,required=True)
    parser.add_argument('--composition-bundle',type=Path)
    args=parser.parse_args()
    policy=json.loads(runtime.private_file('MERRILLFRONT_EXPOSURE_POLICY').read_text())
    bundle=json.loads(args.composition_bundle.read_text()) if args.composition_bundle else None
    funds,receipts=composition_inputs(cache_path() if bundle is None else None,
        json.loads(runtime.private_file('MERRILLFRONT_FUND_SOURCES').read_text()),policy,date.today(),bundle=bundle)
    result=compare(json.load(sys.stdin),reported_positions(args.plan),json.loads(args.trades.read_text()),funds,policy)
    result['warnings']=[f"{s['symbol']}: {w}" for s in receipts for w in s['warnings']]
    print(json.dumps(result,allow_nan=False))

if __name__=='__main__':main()
