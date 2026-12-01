"""Offline conditional approximation through the existing optimizer; no order export.

Consumes explicit reviewed reference scenarios and an invented marked portfolio.
All normalization, exposure accounting and error bounds are computed in Rust.
"""
from copy import deepcopy
from dataclasses import asdict
from datetime import date
from decimal import Decimal as D
import argparse
import hashlib
import json
from pathlib import Path

from . import clock
from .config import Config, Equivalents, SymbolMapping, TaxRates
from .optimizer import CompositionPolicy, OptimizerInputs, compute_optimal_actions
from .optimizer.composition import validate_review
from .merrillfront_trades import module
from .runtime import mode
from .transition import matched_buy_orders
from .views import finalize_buy_orders
from .types import Cash, Portfolio, TaxLot


def inputs(scenario, fixture, binary, today, band):
    if mode() != 'demo' or not fixture.get('fixture_provenance'):
        raise ValueError('Explicit demo mode and invented fixture provenance required')
    holdings=fixture['holdings']
    if any(h['asset_class'] not in ('Equity','Bond','Cash') for h in holdings):
        raise ValueError('Unsupported approximation fixture class')
    cash=[h for h in holdings if h['asset_class']=='Cash']
    if len(cash)!=1:raise ValueError('Exactly one explicit cash balance required')
    lots=tuple(TaxLot(h['symbol'],D(h['value_usd']),D(h['value_usd']),date(2023,1,1),D(1),date(2023,1,1))
        for h in holdings if h['asset_class']!='Cash')
    portfolio=Portfolio(lots,Cash('USD',D(cash[0]['value_usd'])),(),(),today)
    classes={h['symbol']:h['asset_class'] for h in holdings};classes['VT']='Equity'
    mapping=SymbolMapping(_mappings={s:{'Bonds' if c=='Bond' else 'US':D(1)} for s,c in classes.items() if c!='Cash'},_default={},_strict=True)
    config=Config(allocations={'target':{'US':D(fixture['allocation']['equity']),'Bonds':D(fixture['allocation']['bond'])}},
        default_allocation='target',eligible_funds=['VT'],tolerance=D('.01'),expense_ratios={},
        tax_rates=TaxRates(short_term=D(0),long_term=D(0)),max_data_staleness_days=2,wash_sale_window_days=31,
        buy_limit_buffer=D(0),commission_per_share=D(0),min_commission=D(0),estimated_spread_pct=D(0),
        min_cash_reserve=D(cash[0]['value_usd']),loss_carryforward_st=D(0),loss_carryforward_lt=D(0),
        future_cash_needs=(),expected_cash_inflows=())
    policy=CompositionPolicy(bundle={},direct_rows=[],allocation=fixture['allocation'],security_classes=classes,
        binary=Path(binary),today=today,max_company_drift_weight=band,analysis_scenario=scenario, target_basis='published_stock_only_v1', identity_basis='identifiers_only_v1')
    transport=module('composition')
    template=dict(projection=dict(schema_version=2,composition_id=hashlib.sha256(json.dumps(scenario,sort_keys=True).encode()).hexdigest(),
        book=dict(funds={},direct=scenario['direct']),target_fund='VT',target_basis='published_stock_only_v1',
        holdings=holdings,allocation=fixture['allocation']),
        instruments={s:c for s,c in classes.items() if c!='Cash'},max_company_drift_weight=band)
    compiled,_=transport._invoke(dict(template=template,stock_rows=scenario['stock_rows'],assumptions=scenario['assumptions']),binary,'composition-scenario')
    projection,_=transport._invoke(compiled['model_request']['projection'],binary,'composition-project')
    return OptimizerInputs(portfolio,mapping,Equivalents(_pairs={}),config,config.allocations['target'],
        minimum_turnover=True,composition_policy=policy,
        allocation_anchor={'US':float(projection['equity']['actual_usd']),
                           'Bonds':float(projection['bonds']['actual_usd'])})



def run(scenario, fixture, *, binary, destination, today, band='.005'):
    destination=Path(destination);destination.mkdir(parents=True,exist_ok=False)
    def save(name,data):
        (destination/name).write_text(json.dumps(data,indent=2,sort_keys=True,default=str)+'\n')
    with clock.freeze(today):
        data=inputs(scenario,fixture,binary,today,band)
        plan=compute_optimal_actions(data)
        prices={'VT':D(1)};dates={'VT':today.isoformat()}
        orders=matched_buy_orders(plan,data.portfolio,data.config,prices,dates)
        final=finalize_buy_orders(plan,data.portfolio,orders,data.config,data.mapping,data.target_allocation)
        validate_review(final,data.portfolio,orders,policy=data.composition_policy)
        result=final.composition_review['result'];transport=module('composition')
        sensitivity,_=transport._invoke(dict(review=result,drift_error_weights=['0','.0005','.001','.0025','.005','.01','.02']),binary,'composition-sensitivity')
        # Treat unmatched pseudo-groups as unknown mass instead of pretending that
        # their separate labels establish different issuers. Native review owns bounds.
        request=deepcopy(final.composition_review['packet']['request'])
        book=request['projection']['book']
        for weights in book['funds'].values():
            for group in list(weights):
                if group.startswith('unmatched:'):del weights[group]
        for symbol,group in list(book['direct'].items()):
            if group.startswith('unmatched:'):
                del book['direct'][symbol];book['funds'][symbol]={}
                book['fund_coverage'][symbol]=dict(published_equity_weight='1',unweighted_equity_rows=0,zero_weight_equity_rows=0,reported_categories={})
        request['max_unidentified_weight']='1';request['max_company_drift_weight']='1'
        from .optimizer.composition import _trades
        unknown,_=transport._invoke(dict(model=request,trades=_trades(final),transaction_cost_usd=str(final.transaction_cost)),binary,'composition-review')
        save('proposal.json',asdict(final));save('orders.json',[asdict(o) for o in orders])
        save('point-review.json',result);save('unmatched-review.json',unknown);save('sensitivity.json',sensitivity)
        save('inputs.json',dict(scenario=scenario,fixture=fixture,band=band,analysis_date=today.isoformat(),
            synthetic_unit_price='1',synthetic_basis_equals_value=True,zero_costs=True,binary_sha256=hashlib.sha256(Path(binary).read_bytes()).hexdigest()))
        save('summary.json',dict(kind='conditional_approximate_rebalance',assumptions=scenario['assumptions'],
            max_group_drift_weight=band,within_conditional_band=result['within_band'],
            original_portfolio_economics_verified=False,recommendation_eligible=False,
            whole_share_buys=True,sell_quantities_may_be_fractional=True))
    return final


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('scenario','portfolio','binary','destination'):p.add_argument('--'+name,type=Path,required=True)
    p.add_argument('--today',type=date.fromisoformat,required=True);p.add_argument('--band',default='.005')
    a=p.parse_args();result=run(json.loads(a.scenario.read_text()),json.loads(a.portfolio.read_text()),binary=a.binary,
        destination=a.destination,today=a.today,band=a.band)
    print(json.dumps(dict(sells=len(result.sells),buys=len(result.buys),within_band=result.composition_review['result']['within_band'])))


if __name__=='__main__':main()
