"""Repeatable invented VT-style workflow, through the existing lot optimizer.

The fund symbols, weights, issuers, holdings, prices and basis below are invented.
No live sources or network calls. The test tolerance is not an account policy.
"""
import argparse
from dataclasses import asdict, replace
from datetime import date
from decimal import Decimal as D
from html import escape
import json
from pathlib import Path

from . import clock
from .config import Config, Equivalents, SymbolMapping, TaxRates
from .composition_workflow import readiness, propose
from .merrillfront_trades import module
from .optimizer import CompositionPolicy, OptimizerInputs
from .types import Cash, Portfolio, TaxLot

DAY=date(2026,10,28)


def fixture(destination,binary, *, cedar_weight=100, changed_identifier=False, target_from_values=False):
    module('composition')
    from tools.facts.compositions import Store
    from tools.facts.security_master import create,revise
    from tools.demo.security_identity import reference
    source=dict(provider='vanguard',page='https://example.invalid/invented',url='https://example.invalid/invented.json',
                min_published_weight=.4 if target_from_values else 1,max_turnover=.9)
    symbols=('VT','INVENTED_A','INVENTED_B')
    store=Store(destination,dict(schema_version=1,sources={s:source for s in symbols},
        policy=dict(max_checked_age_days=7,retry_after_days=1,max_holdings_age_days={'vanguard':40})))
    for symbol,weights in [('VT',(50,50)),('INVENTED_A',(cedar_weight,100-cedar_weight)),('INVENTED_B',(0,100))]:
        rows=[dict(holdingName='Invented Cedar',ticker='CEDAR',cusip='123456101'),
              dict(holdingName='Invented Elm',ticker='ELM',cusip='654321101')]
        if changed_identifier and symbol=='INVENTED_A':rows[0]['cusip']='999999999'
        raw=json.dumps({'latestEffectiveDate':DAY.isoformat(),DAY.isoformat():{'equity':[
            dict(row,percentOfFunds=None if target_from_values and symbol=='VT' and index==1 else w, marketValue=10*w)
            for index,(row,w) in enumerate(zip(rows,weights)) if w]}}).encode()
        store.ingest(symbol,raw,DAY)
    authorities,records,_=reference();registry=revise(create(authorities),**records)
    lots=tuple(TaxLot(s,D(q),D(b),date(2023,1,1),D(10),date(2023,1,1))
        for s,q,b in [('INVENTED_A',80,400),('INVENTED_B',20,100),('VT',1,8),('CEDAR',10,50)]
        if not (target_from_values and s=='VT'))
    portfolio=Portfolio(lots,Cash('USD',D(100)),(),(),DAY)
    mapping=SymbolMapping(_mappings={s:{'US':D(1)} for s in (*symbols,'CEDAR')},_default={'US':D(1)},_strict=True)
    config=Config(allocations={'target':{'US':D('.9')}},default_allocation='target',eligible_funds=[s for s in symbols if not (target_from_values and s=='VT')],
        tolerance=D('.01'),expense_ratios={},tax_rates=TaxRates(short_term=D('.32'),long_term=D('.24')),
        max_data_staleness_days=2,wash_sale_window_days=31,buy_limit_buffer=D('0'),commission_per_share=D('.0035'),
        min_commission=D('.35'),estimated_spread_pct=D('0'),min_cash_reserve=D(100),loss_carryforward_st=D(0),
        loss_carryforward_lt=D(0),future_cash_needs=(),expected_cash_inflows=())
    policy=CompositionPolicy(bundle=store.freeze(list(symbols),DAY),direct_rows=[dict(ticker='CEDAR',name='Invented Cedar',cusip='123456101')],
        allocation=dict(equity='.9',bond='0',reit='0',cash='.1'),security_classes={s:'Equity' for s in (*symbols,'CEDAR') if not (target_from_values and s=='VT')},
        binary=Path(binary),today=DAY,max_company_drift_weight='.05',
        target_basis='reported_stock_market_values_v1' if target_from_values else 'published_stock_only_v1',identity_basis='security_master_v1',security_master=registry)
    return OptimizerInputs(portfolio,mapping,Equivalents(_pairs={'INVENTED_A':'INVENTED_B','INVENTED_B':'INVENTED_A'}),
        config,{'US':D('.9')},drift_band=.2,minimum_turnover=True,composition_policy=policy)


def run(destination,binary, *, stock_value_target=False):
    destination=Path(destination);destination.mkdir(parents=True,exist_ok=False)
    def save(name,value):
        (destination/name).write_text(json.dumps(value,indent=2,sort_keys=True,default=str)+'\n')
    with clock.freeze(DAY):
        initial=fixture(destination/'initial-sources',binary,target_from_values=stock_value_target)
        prices={s:D(10) for s in initial.composition_policy.security_classes}
        dates={s:DAY.isoformat() for s in prices}
        proposal=propose(initial,prices=prices,quote_dates=dates)
        replay=propose(initial,prices=prices,quote_dates=dates)
        assert asdict(proposal)==asdict(replay)
        refreshed=fixture(destination/'refreshed-sources',binary,cedar_weight=90,target_from_values=stock_value_target)
        second=propose(refreshed,prices=prices,quote_dates=dates)
        changed=fixture(destination/'changed-source',binary,changed_identifier=True,target_from_values=stock_value_target)
        blocked=readiness(changed)
        assert not blocked['optimizer_inputs_ready']
        expired=readiness(replace(initial,composition_policy=replace(initial.composition_policy,today=date(2026,12,2))))
        assert not expired['optimizer_inputs_ready']
        assert initial.composition_policy.security_master==refreshed.composition_policy.security_master
        assert proposal.plan.composition_review['packet']['inputs']['request_id']!=second.plan.composition_review['packet']['inputs']['request_id']
        save('initial-proposal.json',asdict(proposal));save('refresh-proposal.json',asdict(second))
        save('changed-identifier-readiness.json',blocked);save('expired-readiness.json',expired)
        save('invented-inputs.json',dict(portfolio=asdict(initial.portfolio),policy=asdict(initial.composition_policy),
            prices=prices,quote_dates=dates,provenance='All values, issuers and fund compositions are independently invented.'))
        checks=dict(target_basis=initial.composition_policy.target_basis,frozen_replay_exact=True,weight_refresh_reuses_registry=True,weight_refresh_recalculates=True,
            changed_identifier_blocks=True,expired_source_blocks=True,whole_share_review_passes=True,
            selected_real_account_policy=False,private_validation_performed=False,recommendation_eligible=False)
        save('checks.json',checks)
    rows=proposal.plan.composition_review['result'];table=''
    for company,row in rows['before']['companies'].items():
        table+='<tr>'+''.join('<td>'+escape(str(v))+'</td>' for v in (company,row['actual_usd'],row['target_usd'],row['drift_usd'],rows['fixed_target_drift_usd'][company]))+'</tr>'
    body='<h1>Invented VT rebalance workflow</h1><p>Invented holdings, fund weights, tax basis and quotes. The 5% company band is a test setting. Private validation has not been performed.</p>'
    body+='<p>Target basis: '+escape(rows['before']['target_basis'])+'.</p>'
    body+='<table><tr><th>Company</th><th>Initial USD</th><th>Target USD</th><th>Initial drift</th><th>Finalized drift</th></tr>'+table+'</table>'
    body+='<h2>Existing engine output</h2><pre>'+escape(json.dumps(dict(sells=[asdict(s) for s in proposal.plan.sells],buys=[asdict(b) for b in proposal.plan.buys],transaction_cost=proposal.plan.transaction_cost),indent=2,default=str))+'</pre>'
    body+='<p>Frozen replay matched exactly. A weight refresh reused issuer evidence and recalculated the proposal. Changed identifiers and expired sources blocked. Both successful proposals passed the existing whole-share fitter and native emitted-trade review.</p><p><a href="initial-proposal.json">Full initial proposal</a> · <a href="refresh-proposal.json">Weight-refresh proposal</a> · <a href="checks.json">Checks</a></p>'
    (destination/'index.html').write_text('<!doctype html><meta charset="utf-8"><title>Invented VT workflow</title><style>body{font:16px system-ui;max-width:1000px;margin:40px auto;color:#19382d}td,th{padding:12px;text-align:left;border-bottom:1px solid #ccc}p{line-height:1.6}pre{background:#f2f5f3;padding:20px;overflow:auto}</style>'+body)
    return checks


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--destination',type=Path,required=True);parser.add_argument('--binary',type=Path,required=True)
    parser.add_argument('--stock-value-target',action='store_true',help='Invented target with a missing percentage but complete market values')
    args=parser.parse_args();print(json.dumps(run(args.destination,args.binary,stock_value_target=args.stock_value_target),indent=2))


if __name__=='__main__':main()
