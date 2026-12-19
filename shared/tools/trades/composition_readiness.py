"""Offline portfolio-wide readiness for the existing company-constrained optimizer.

All exposure dollars and eligibility checks come from shared Rust. This report
never runs trades, chooses a tolerance, upgrades identity evidence or refreshes
sources. Private validation is deliberately a separate, unperformed step.
"""
from decimal import Decimal

from tools.comparison.contract import seal
from tools.trades.composition import TARGET_BASES, prepare, stated, _invoke


def inspect(bundle, portfolio, *, binary, today, identity_basis, candidates=(),
            max_company_drift_weight=None, max_unidentified_weight=None,
            max_ignored_fund_weight=None, unsourced_as_unidentified=()):
    """Diagnose the full scope, including unheld buy candidates and target.

    `identity_basis='identifiers_only_v1'` is an explicit caller choice: exact
    shared identifiers without issuer evidence, reported as such.
    """
    if identity_basis != 'identifiers_only_v1':
        raise ValueError('Readiness requires a verified identity basis')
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
    try:
        inputs = prepare(bundle, portfolio['holdings'], portfolio.get('direct_rows',[]), portfolio['allocation'],
            today=today, target_fund=result['target_fund'], target_basis=result['target_basis'],
            identity_basis=identity_basis,
            max_ignored_fund_weight=max_ignored_fund_weight,
            unsourced_as_unidentified=unsourced_as_unidentified)
        result['inputs'] = inputs
        native, engine = _invoke(inputs['request'], binary, 'composition-project')
    except (ValueError, OSError) as error:
        block('source_or_projection_invalid','portfolio','Repair the dated source or classification error; do not suppress it.',str(error))
        return finish()
    result.update(projection=native, engine_id=engine, inputs=inputs)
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
        result['sources'].append(dict(symbol=symbol,held=bool(holdings),asset_class=instruments.get(symbol,'Equity'),
            candidate=symbol in {r['symbol'] for r in candidates},
            target=symbol==result['target_fund'],source_date=snapshot['fund']['as_of'] if snapshot else None,
            reviewed_noncompany_nav_usd=view['actual_coverage'].get('reviewed_noncompany_nav_usd','0'),
            derivative_company_exposure_usd=view['actual_coverage'].get('derivative_company_exposure_usd','0'),
            published=snapshot['fund']['coverage'] if snapshot else None,
            actual_coverage=view['actual_coverage'],holding_value_usd=view['portfolio_usd']))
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
