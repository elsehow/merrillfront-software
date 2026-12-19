"""Actual native arithmetic and the rebalancing rule; all inputs invented."""
from dataclasses import replace
from datetime import date
from decimal import Decimal as D
import os
from pathlib import Path
import pytest
from src.planner import clock
from src.planner.composition_demo import DAY, fixture
from src.planner.composition_workflow import readiness, propose
from src.planner.optimizer.errors import PostconditionViolation


@pytest.fixture
def case(tmp_path,monkeypatch):
    # A future implementation must not silently add quote/source fetches.
    import socket
    def forbidden(*args,**kwargs):raise AssertionError('Offline workflow attempted network')
    monkeypatch.setattr(socket.socket,'connect',forbidden)
    monkeypatch.setenv('MERRILLFRONT_MODE','demo')
    with clock.freeze(DAY):
        inputs=fixture(tmp_path/'store',Path(os.environ['MERRILLFRONT_BIN_DIR'])/'finplan')
        yield inputs


def test_shared_direct_and_fund_exposure_reaches_finalized_rule_basket(case):
    prices={s:D(10) for s in case.composition_policy.security_classes}
    dates={s:DAY.isoformat() for s in prices}
    proposal=propose(case,prices=prices,quote_dates=dates)
    assert proposal.readiness['optimizer_inputs_ready']
    report=proposal.plan.composition_review['result']
    assert D(report['before']['companies']['company:cedar']['actual_usd'])==905
    assert D(report['before']['companies']['company:cedar']['target_usd'])==D('544.5')
    assert report['within_band'] and proposal.plan.sells and proposal.orders
    assert all(o.shares==int(o.shares) for o in proposal.orders)
    # Cedar is the only company held above its target: only its holdings are sold, and only the benchmark fund is bought.
    assert {s.symbol for s in proposal.plan.sells}=={'INVENTED_A'}
    assert {o.symbol for o in proposal.orders}=={'VT'}
    assert proposal.plan.solver_status=='rule' and proposal.plan.rule['outside_company_limit']==[]
    assert report['recommendation_eligible'] is False


def test_missing_and_stale_quotes_fail_without_network(case):
    with pytest.raises(ValueError,match='frozen buy quote'):
        propose(case,prices={},quote_dates={})
    prices={s:D(10) for s in case.composition_policy.security_classes}
    with pytest.raises(ValueError,match='stale or future'):
        propose(case,prices=prices,quote_dates={s:'2026-10-01' for s in prices})


def test_unheld_candidate_missing_evidence_blocks(case):
    policy=replace(case.composition_policy,security_classes={**case.composition_policy.security_classes,'UNKNOWN':'Equity'})
    result=readiness(replace(case,composition_policy=policy))
    assert not result['optimizer_inputs_ready']
    assert any(b['code']=='native_optimizer_rejected' and 'candidate UNKNOWN' in b['detail'] for b in result['blockers'])


def test_changed_identity_expired_sources_and_unselected_policy_are_distinct(case,tmp_path):
    changed=fixture(tmp_path/'changed',case.composition_policy.binary,changed_identifier=True)
    result=readiness(changed)
    assert not result['optimizer_inputs_ready']
    assert any(b['code']=='unidentified_stock' for b in result['blockers'])
    expired=readiness(replace(case,composition_policy=replace(case.composition_policy,today=date(2026,12,2))))
    assert any(b['code']=='source_or_projection_invalid' for b in expired['blockers'])
    unset=readiness(replace(case,composition_policy=replace(case.composition_policy,max_company_drift_weight=None)))
    assert not unset['optimizer_inputs_ready']
    assert any(b['code']=='matching_policy_unselected' for b in unset['blockers'])


def test_registry_required_and_no_conflicting_classification_passes(case):
    with pytest.raises(ValueError,match='registry required'):
        readiness(replace(case,composition_policy=replace(case.composition_policy,identity_basis='identifiers_only_v1')))
    policy=replace(case.composition_policy,additional_holdings=(dict(symbol='INVENTED_A',asset_class='Bond',value_usd='10'),))
    assert not readiness(replace(case,composition_policy=policy))['optimizer_inputs_ready']


def test_reported_market_values_fill_target_only_and_reach_whole_share_review(case,tmp_path):
    import json
    from tools.facts.compositions import Store
    source=dict(provider='vanguard',page='https://example.invalid/page',url='https://example.invalid/file',
        min_published_weight=.4,max_turnover=.9)
    store=Store(tmp_path/'value-target',dict(schema_version=1,
        sources={s:source for s in ('VT','INVENTED_A','INVENTED_B')},policy=case.composition_policy.bundle['policy']))
    for symbol,weights in [('VT',(50,None)),('INVENTED_A',(100,0)),('INVENTED_B',(0,100))]:
        rows=[dict(holdingName='Invented Cedar',ticker='CEDAR',cusip='123456101',percentOfFunds=weights[0],marketValue=500),
              dict(holdingName='Invented Elm',ticker='ELM',cusip='654321101',percentOfFunds=weights[1],marketValue=500)]
        store.ingest(symbol,json.dumps({'latestEffectiveDate':DAY.isoformat(),DAY.isoformat():{'equity':rows}}).encode(),DAY)
    policy=replace(case.composition_policy,bundle=store.freeze(['VT','INVENTED_A','INVENTED_B'],DAY),
        target_basis='reported_stock_market_values_v1',
        security_classes={k:v for k,v in case.composition_policy.security_classes.items() if k!='VT'})
    inputs=replace(case,composition_policy=policy,
        portfolio=replace(case.portfolio,lots=tuple(lot for lot in case.portfolio.lots if lot.symbol!='VT')),
        config=replace(case.config,eligible_funds=['INVENTED_A','INVENTED_B']))
    # The values fill the target, but the rule buys the benchmark: one that is not a classified, buyable fund is refused.
    ready=readiness(inputs)
    assert ready['optimizer_inputs_ready'] and ready['target_value_rows']==2
    prices={s:D(10) for s in ('INVENTED_A','INVENTED_B','INVENTED_BOND')}
    with pytest.raises(ValueError,match='benchmark fund must be classified'):
        propose(inputs,prices=prices,quote_dates={s:DAY.isoformat() for s in prices})
    # Holding the same incomplete fund is still prohibited.
    rejected=replace(inputs,portfolio=case.portfolio,
        composition_policy=replace(policy,security_classes=case.composition_policy.security_classes))
    assert not readiness(rejected)['optimizer_inputs_ready']
    # A truly missing value is an actionable source error, never an inferred zero.
    rows=[dict(holdingName='Invented Cedar',cusip='123456101',percentOfFunds=50,marketValue=500),
          dict(holdingName='Invented Elm',cusip='654321101',percentOfFunds=None,marketValue=None)]
    store.ingest('VT',json.dumps({'latestEffectiveDate':DAY.isoformat(),DAY.isoformat():{'equity':rows}}).encode(),DAY)
    missing=readiness(replace(inputs,composition_policy=replace(policy,bundle=store.freeze(['VT','INVENTED_A','INVENTED_B'],DAY))))
    assert missing['projection'] is None and not missing['optimizer_inputs_ready']
    issue=next(b for b in missing['blockers'] if b['code']=='missing_target_market_values')
    assert issue['detail'][0]['observation']['metadata']['cusip']=='654321101'


def signed_case(case,tmp_path,share_price=D(10)):
    from tools.demo.economic_identity import reference
    from src.planner.config import SymbolMapping
    review,authorities=reference(tmp_path/'evidence',as_of=DAY.isoformat())
    lots=tuple(replace(lot,symbol='SIGNED' if lot.symbol=='INVENTED_A' else lot.symbol,
        quantity=lot.market_value/share_price,market_price=share_price) for lot in case.portfolio.lots)
    policy=replace(case.composition_policy,economic_reviews=review,economic_authorities=authorities,
        economic_evidence_root=str(tmp_path/'evidence'),security_classes={**case.composition_policy.security_classes,'SIGNED':'Equity'})
    mapping=SymbolMapping(_mappings={**case.mapping._mappings,'SIGNED':{'US':D(1)}},_default={'US':D(1)},_strict=True)
    config=replace(case.config,eligible_funds=[*case.config.eligible_funds,'SIGNED'])
    return replace(case,portfolio=replace(case.portfolio,lots=lots),composition_policy=policy,mapping=mapping,config=config)


def test_signed_ledger_reaches_rule_whole_shares_and_final_review(case,tmp_path):
    signed=signed_case(case,tmp_path,share_price=D(1))
    prices={s:D(1) for s in signed.composition_policy.security_classes}
    proposal=propose(signed,prices=prices,quote_dates={s:DAY.isoformat() for s in prices})
    assert proposal.readiness['optimizer_inputs_ready']
    packet=proposal.plan.composition_review['packet']
    assert D(packet['model']['exposures']['SIGNED']['company:elm'])==D('-.2')
    assert D(packet['model']['before']['actual_coverage']['reviewed_noncompany_nav_usd'])==D(-80)
    assert packet['inputs']['economic_admission']['resolutions']['SIGNED']
    assert any(s.symbol=='SIGNED' for s in proposal.plan.sells)
    assert proposal.orders and all(o.shares==int(o.shares) for o in proposal.orders)
    assert proposal.plan.composition_review['result']['within_band']
    assert not proposal.plan.composition_review['result']['recommendation_eligible']
    from src.planner.optimizer.composition import validate_review
    next((tmp_path/'evidence').glob('*.raw')).write_bytes(b'changed after proposal')
    with pytest.raises(ValueError,match='Changed retained economic'):
        validate_review(proposal.plan,signed.portfolio,proposal.orders,policy=signed.composition_policy)


def test_changed_economic_bytes_block_normal_workflow(case,tmp_path):
    signed=signed_case(case,tmp_path)
    next((tmp_path/'evidence').glob('*.raw')).write_bytes(b'changed evidence')
    report=readiness(signed)
    assert not report['optimizer_inputs_ready']
    assert any('Changed retained economic' in str(b['detail']) for b in report['blockers'])


def test_signed_ledger_company_limit_holds_both_sides_and_a_coarse_purchase_is_refused(case,tmp_path):
    # Cedar starts 440.50 above its target and Elm 499.50 below; the limit is 60.50. A dollar moved from the signed
    # fund to the benchmark fund takes 60 cents off Cedar and adds 70 cents to Elm: 63 shares for Elm, one more for Cedar.
    signed=signed_case(case,tmp_path)
    prices={s:D(10) for s in signed.composition_policy.security_classes}
    dates={s:DAY.isoformat() for s in prices}
    proposal=propose(signed,prices=prices,quote_dates=dates)
    assert [(s.symbol,s.quantity) for s in proposal.plan.sells]==[('SIGNED',64)]
    assert [(o.symbol,o.shares) for o in proposal.orders]==[('VT',63)]
    result=proposal.plan.composition_review['result']
    assert result['within_band'] and proposal.plan.rule['reasons']=={'0':'company_limit'}
    assert {k:D(v) for k,v in result['fixed_target_drift_usd'].items()}=={'company:cedar':D('51.5'),'company:elm':D('-56.5')}
    # At a hundred dollars a share the same proceeds buy six shares, and Elm stays 71.50 below: the booked basket is refused.
    with pytest.raises(PostconditionViolation) as refused:
        propose(signed,prices={**prices,'VT':D(100)},quote_dates=dates)
    assert [v.kind for v in refused.value.violations]==['company_band']
    assert 'company:elm' in str(refused.value)


def test_economic_readiness_cli_matches_broker_and_retains_blocked_report(case,tmp_path):
    import json
    import subprocess
    import sys
    from src.planner.composition import marked_holdings
    from src.planner.merrillfront_trades import module
    signed=signed_case(case,tmp_path)
    policy=signed.composition_policy
    portfolio=dict(holdings=marked_holdings([signed.portfolio],policy.security_classes),
        direct_rows=policy.direct_rows,allocation=policy.allocation,target_fund=policy.target_fund,
        target_basis=policy.target_basis,candidates=[dict(symbol=s,asset_class=c) for s,c in policy.security_classes.items()])
    files={'bundle':policy.bundle,'portfolio':portfolio,'master':policy.security_master,
           'economic-reviews':policy.economic_reviews,'economic-authorities':policy.economic_authorities}
    args=[sys.executable,'-m','tools.trades.composition_readiness','--binary',str(policy.binary),
          '--today',DAY.isoformat(),'--economic-evidence-root',policy.economic_evidence_root,
          '--max-company-drift-weight',policy.max_company_drift_weight,'--require-ready',
          '--identity-basis',policy.identity_basis]
    for name,value in files.items():
        path=tmp_path/(name+'.json');path.write_text(json.dumps(value));args.extend(['--'+name,str(path)])
    cwd=Path(module('composition').__file__).resolve().parents[2]
    accepted=tmp_path/'cli-accepted'
    run=subprocess.run([*args,'--destination',str(accepted)],cwd=cwd,capture_output=True,text=True,timeout=30)
    assert run.returncode==0,run.stderr
    assert json.loads((accepted/'readiness.json').read_text())==readiness(signed)
    next((tmp_path/'evidence').glob('*.raw')).write_bytes(b'changed')
    blocked=tmp_path/'cli-blocked'
    run=subprocess.run([*args,'--destination',str(blocked)],cwd=cwd,capture_output=True,text=True,timeout=30)
    assert run.returncode==3,run.stderr
    report=json.loads((blocked/'readiness.json').read_text())
    assert not report['optimizer_inputs_ready'] and (blocked/'index.html').exists()
    assert any('Changed retained economic' in str(b['detail']) for b in report['blockers'])


def test_readiness_exposes_source_age_even_when_refresh_is_recent(case):
    fresh=readiness(case)
    age=[w for w in fresh['warnings'] if w['code']=='source_age']
    assert age and all('source_id' in w['evidence'] and 'age_days' in w['evidence'] for w in age)
    stale=readiness(replace(case, composition_policy=replace(case.composition_policy,today=date(2027,1,2))))
    assert not stale['optimizer_inputs_ready']
    assert any(w['code']=='holdings_stale' for w in stale['warnings'])
    assert any(w['code']=='existing_gate_blocked' for w in stale['warnings'])
    assert 'execution_and_settlement' in stale['warning_assessment']['unassessed_domains']
