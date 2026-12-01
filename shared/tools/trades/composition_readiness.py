"""Offline portfolio-wide readiness for the existing company-constrained optimizer.

All exposure dollars and eligibility checks come from shared Rust. This report
never runs trades, chooses a tolerance, upgrades identity evidence or refreshes
sources. Private validation is deliberately a separate, unperformed step.
"""
from datetime import date
from decimal import Decimal
from html import escape
import argparse
import json
from pathlib import Path

from tools.comparison.contract import seal
from tools.trades.composition import TARGET_BASES, prepare, stated, _invoke


def inspect(bundle, portfolio, *, master, binary, today, identity_basis, candidates=(),
            max_company_drift_weight=None, max_unidentified_weight=None,
            economic_reviews=None, economic_authorities=None, economic_evidence_root=None, economic_max_age_days=7,
            max_ignored_fund_weight=None, unsourced_as_unidentified=()):
    """Diagnose the full scope, including unheld buy candidates and target.

    `identity_basis='identifiers_only_v1'` is an explicit caller choice: exact
    shared identifiers without issuer evidence, reported as such, no registry.
    """
    if identity_basis not in ('security_master_v1', 'identifiers_only_v1'):
        raise ValueError('Readiness requires a verified identity basis')
    registry_required = identity_basis == 'security_master_v1'
    if not registry_required and master is not None:
        raise ValueError('Select security_master_v1 explicitly to use a registry')
    result = dict(kind='vt_rebalance_readiness', schema_version=1,
        evaluated_on=today.isoformat(), bundle_id=bundle.get('content_sha256'),
        identity_basis=identity_basis, target_fund=portfolio.get('target_fund','VT'),
        target_basis=stated(portfolio, 'target_basis', TARGET_BASES), scope='company exposure in the declared equity allocation',
        mandate=dict(max_company_drift_weight=max_company_drift_weight,
                     max_unidentified_weight=max_unidentified_weight),
        blockers=[], sources=[], projection=None, native_model=None,
        optimizer_inputs_ready=False, recommendation_eligible=False,
        private_validation=dict(status='not_performed', reason='Separate authorized environment required'))
    if max_ignored_fund_weight is not None:
        result['mandate']['max_ignored_fund_weight'] = max_ignored_fund_weight
    if unsourced_as_unidentified:
        result['mandate']['unsourced_as_unidentified'] = sorted(set(unsourced_as_unidentified))
    from tools.trades.rebalance_warnings import context, assess
    warning_facts = context(bundle, evaluated_on=today, identity_basis=identity_basis)
    def finish():
        findings = [dict(code='existing_gate_blocked', scope=b['scope'],
                        evidence=dict(gate_code=b['code'], detail=str(b.get('detail') or ''),
                                      next_action=b['next_action'])) for b in result['blockers']]
        if master is None:
            findings.append(dict(code='issuer_relationship_unverified', scope='portfolio'))
        if max_company_drift_weight is None:
            findings.append(dict(code='policy_unselected', scope='portfolio'))
        diagnostics = assess(warning_facts, binary=binary, projection=result['projection'], findings=findings,
                             expected_engine=result.get('engine_id'))
        result['warnings'] = diagnostics['warnings']
        result['warning_assessment'] = diagnostics
        return seal(result)
    blockers = result['blockers']
    def block(code, scope, action, detail=None):
        blockers.append(dict(code=code,scope=scope,next_action=action,detail=detail))
    if master is None and registry_required:
        block('issuer_registry_missing','portfolio','Supply an explicit dated security-to-company registry; identifier comparison groups do not prove issuers.')
    if max_company_drift_weight is None:
        block('matching_policy_unselected','portfolio','Select an explicit maximum company drift for the intended equity allocation.')
    instruments = {}
    for row in portfolio['holdings']:
        if row['asset_class'] == 'Cash':
            continue
        previous = instruments.setdefault(row['symbol'],row['asset_class'])
        if previous != row['asset_class']:
            block('classification_conflict',row['symbol'],'Reconcile instrument classifications.')
    for row in candidates:
        previous = instruments.setdefault(row['symbol'],row['asset_class'])
        if previous != row['asset_class']:
            block('classification_conflict',row['symbol'],'Reconcile buy-candidate and holding classifications.')
    if master is None and registry_required:
        return finish()
    try:
        inputs = prepare(bundle, portfolio['holdings'], portfolio.get('direct_rows',[]), portfolio['allocation'],
            today=today, target_fund=result['target_fund'], target_basis=result['target_basis'],
            identity_basis=identity_basis,security_master=master,
            economic_reviews=economic_reviews,economic_authorities=economic_authorities,
            economic_evidence_root=economic_evidence_root,economic_max_age_days=economic_max_age_days,
            max_ignored_fund_weight=max_ignored_fund_weight,
            unsourced_as_unidentified=unsourced_as_unidentified)
        result['inputs'] = inputs
        if 'target_value_resolution' in inputs:
            values = inputs['target_value_resolution']
            result['target_value_rows'] = len(values)
            result['resolved_target_value_rows'] = sum(r['status']=='resolved' for r in values)
            missing = [dict(row_id=r['row_id'], observation=r['observation']) for r in values
                       if r['market_value_decimal'] is None]
            if missing:
                block('missing_target_market_values',result['target_fund'],
                    'Obtain dated valuations for these source rows; a blank value is not zero.',missing)
        native, engine = _invoke(inputs['request'], binary, 'composition-project')
    except (ValueError, OSError) as error:
        block('source_or_projection_invalid','portfolio','Repair the dated source or classification error; do not suppress it.',str(error))
        return finish()
    result.update(projection=native, engine_id=engine, inputs=inputs)
    if 'identity_resolution' in inputs:
        result['identity_counts'] = inputs['identity_resolution']['counts']
    if 'target_value_resolution' in inputs:
        result['target_value_rows'] = len(inputs['target_value_resolution'])
        result['resolved_target_value_rows'] = sum(r['status']=='resolved' for r in inputs['target_value_resolution'])
    # Exact native diagnostics, not a parallel Python readiness calculation.
    for scope in ('actual','target'):
        coverage=native[scope+'_coverage']
        for key, action in (
            ('missing_source_usd','Obtain a reviewed dated source or direct-security identity.'),
            ('legacy_unclassified_usd','Replace legacy coverage with explicit source facts.'),
            ('outside_published_stock_basis_usd','Obtain classified cash/reserve and quantified derivative exposure evidence.')):
            if Decimal(coverage[key]) != 0:
                block(key,scope,action,coverage[key])
        for key, action in (
            ('legacy_unverified_symbols','Replace legacy coverage with explicit source facts.'),
            ('unweighted_stock_symbols','Obtain missing stock weights; an unidentified-stock budget cannot quantify absent weights.'),
            ('estimated_identity_symbols','Replace estimates with dated identity evidence.'),
            ('reported_nonstock_symbols','Classify and quantify non-stock economic exposures, including reported zero-weight derivatives.')):
            if coverage[key]:block(key,scope,action,coverage[key])
        if Decimal(coverage['unidentified_published_stock_usd']) != 0:
            block('unidentified_stock_requires_native_budget_check' if max_unidentified_weight is not None else 'unidentified_stock',
                scope,'Resolve dated issuer identities or pass an explicitly selected bounded-stock policy through native verification.',
                coverage['unidentified_published_stock_usd'])
    # Value every actual instrument separately with native accounting. The target
    # may be unheld; its source diagnostics still appear without invented dollars.
    symbols=sorted(set(instruments)|{result['target_fund']})
    for symbol in symbols:
        holdings=[r for r in portfolio['holdings'] if r['symbol']==symbol]
        request=dict(inputs['request'],holdings=holdings)
        view, check_engine = _invoke(request,binary,'composition-project')
        if check_engine!=engine:raise ValueError('Native engine changed during readiness inspection')
        snapshot=bundle['snapshots'].get(symbol)
        resolved=[r for r in inputs.get('identity_resolution',{}).get('rows',[]) if r.get('fund')==symbol or r.get('symbol')==symbol]
        economic = (economic_reviews or {}).get('funds',{}).get(symbol)
        if economic:
            resolved = [r['resolution'] for r in inputs['economic_admission']['resolutions'][symbol]]
        result['sources'].append(dict(symbol=symbol,held=bool(holdings),asset_class=instruments.get(symbol,'Equity'),
            candidate=symbol in {r['symbol'] for r in candidates},
            target=symbol==result['target_fund'],source_date=snapshot['fund']['as_of'] if snapshot else (economic['as_of'] if economic else None),
            economic_source_id=economic['ledger']['source_id'] if economic else None,
            reviewed_noncompany_nav_usd=view['actual_coverage'].get('reviewed_noncompany_nav_usd','0'),
            derivative_company_exposure_usd=view['actual_coverage'].get('derivative_company_exposure_usd','0'),
            published=snapshot['fund']['coverage'] if snapshot else None,
            actual_coverage=view['actual_coverage'],holding_value_usd=view['portfolio_usd'],
            identity_rows=len(resolved),resolved_rows=sum(r['status']=='resolved' for r in resolved)))
    if max_company_drift_weight is not None:
        request=dict(projection=inputs['request'],instruments=instruments,
            max_company_drift_weight=max_company_drift_weight,max_unidentified_weight=max_unidentified_weight)
        try:
            model, check_engine = _invoke(request,binary,'composition-optimizer')
            if check_engine!=engine:raise ValueError('Native engine changed during readiness inspection')
            result['native_model']=model
            # Native acceptance is authoritative for the quantified unknown budget.
            blockers[:]=[b for b in blockers if b['code']!='unidentified_stock_requires_native_budget_check']
        except ValueError as error:
            block('native_optimizer_rejected','portfolio','Resolve native coverage, candidate or policy errors before solving.',str(error))
    result['optimizer_inputs_ready']=result['native_model'] is not None and not blockers
    result['next_steps']=[
        'Run the existing lot optimizer and its existing whole-share fitter only when inputs are ready.',
        'Re-run native emitted-trade review and existing tax, cash, lot, wash and account gates.',
        'Validate actual account inputs in the separately authorized private environment; this report grants no trade authority.']
    return finish()


def write_report(result,destination):
    destination=Path(destination);destination.mkdir(parents=True,exist_ok=False)
    (destination/'readiness.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    def table(rows,fields):
        return '<table><tr>'+''.join('<th>'+escape(label)+'</th>' for _,label in fields)+'</tr>'+''.join(
            '<tr>'+''.join('<td>'+escape(str(row.get(key,'')))+'</td>' for key,_ in fields)+'</tr>' for row in rows)+'</table>'
    body='<h1>VT rebalance readiness</h1><p>Evaluated '+escape(result['evaluated_on'])+'. Company exposure within the declared equity allocation.</p>'
    body+='<p>'+('Exposure inputs accepted for optimization.' if result['optimizer_inputs_ready'] else 'Exposure inputs need further work before optimization.')+' Private validation has not been performed.</p>'
    body+='<p>Target basis: '+escape(result['target_basis'])+'.</p>'
    if result['projection'] is None:
        body+='<p>A complete exposure projection could not be computed. Further portfolio checks remain.</p>'
    body+='<h2>Required work</h2>'+table(result['blockers'],[('scope','Scope'),('code','Issue'),('detail','Evidence'),('next_action','Next action')])
    body+='<h2>Sources</h2>'+table(result['sources'],[('symbol','Instrument'),('source_date','Holdings date'),('holding_value_usd','Actual marked USD'),('resolved_rows','Resolved rows'),('identity_rows','Observed rows'),('reviewed_noncompany_nav_usd','Reviewed non-stock NAV USD'),('derivative_company_exposure_usd','Derivative company exposure USD'),('published','Published coverage')])
    body+='<p><a href="readiness.json">Full native projections and evidence</a>. Input readiness is not solver feasibility, recommendation eligibility or trade authorization.</p>'
    (destination/'index.html').write_text('<!doctype html><meta charset="utf-8"><title>VT rebalance readiness</title><style>body{font:16px system-ui;max-width:1300px;margin:40px auto;padding:20px;color:#18352d}table{border-collapse:collapse;font-size:13px}td,th{padding:10px;text-align:left;border-bottom:1px solid #ddd;vertical-align:top;overflow-wrap:anywhere}p{line-height:1.6}</style>'+body)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ('bundle','portfolio','binary','destination'):
        parser.add_argument('--'+key,type=Path,required=True)
    parser.add_argument('--master',type=Path)
    parser.add_argument('--today',type=date.fromisoformat,required=True)
    parser.add_argument('--max-company-drift-weight')
    parser.add_argument('--max-unidentified-weight')
    parser.add_argument('--max-ignored-fund-weight',
                        help='Explicit limit on a fund share outside its published, weighted stocks that may be ignored')
    parser.add_argument('--identity-basis',choices=['security_master_v1','identifiers_only_v1'],required=True)
    parser.add_argument('--unsourced-as-unidentified',nargs='*',default=[],
                        help='Held symbols explicitly accepted without a source; counted as unidentified stock')
    parser.add_argument('--economic-reviews',type=Path)
    parser.add_argument('--economic-authorities',type=Path)
    parser.add_argument('--economic-evidence-root',type=Path)
    parser.add_argument('--economic-max-age-days',type=int,default=7)
    parser.add_argument('--require-ready',action='store_true',
                        help='Retain the report, then exit 3 if native inputs are blocked')
    args=parser.parse_args()
    economic_args=(args.economic_reviews,args.economic_authorities,args.economic_evidence_root)
    if any(economic_args) and not all(economic_args):
        parser.error('Economic reviews, authorities and retained evidence root must be supplied together')
    if args.economic_max_age_days < 1:
        parser.error('Economic ledger age limit must be positive')
    portfolio=json.loads(args.portfolio.read_text())
    result=inspect(json.loads(args.bundle.read_text()),portfolio,
        master=json.loads(args.master.read_text()) if args.master else None,binary=args.binary,today=args.today,
        candidates=portfolio.get('candidates',[]),max_company_drift_weight=args.max_company_drift_weight,
        max_unidentified_weight=args.max_unidentified_weight,
        max_ignored_fund_weight=args.max_ignored_fund_weight,identity_basis=args.identity_basis,
        unsourced_as_unidentified=args.unsourced_as_unidentified,
        economic_reviews=json.loads(args.economic_reviews.read_text()) if args.economic_reviews else None,
        economic_authorities=json.loads(args.economic_authorities.read_text()) if args.economic_authorities else None,
        economic_evidence_root=args.economic_evidence_root,economic_max_age_days=args.economic_max_age_days)
    write_report(result,args.destination)
    print(json.dumps(dict(optimizer_inputs_ready=result['optimizer_inputs_ready'],blockers=len(result['blockers']),
                         report=str(args.destination/'index.html'))))
    if args.require_ready and not result['optimizer_inputs_ready']:
        raise SystemExit(3)


if __name__=='__main__':main()
