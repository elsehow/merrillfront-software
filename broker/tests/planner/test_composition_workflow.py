"""Actual native arithmetic and the rebalancing rule; all inputs invented."""
from dataclasses import replace
from datetime import date
from decimal import Decimal as D
import os
from pathlib import Path
import pytest
from src.planner import clock
from tests.planner.composition_case import DAY, fixture
from src.planner.composition_workflow import readiness, propose


@pytest.fixture
def case(tmp_path,monkeypatch):
    # A future implementation must not silently add quote/source fetches.
    import socket
    def forbidden(*args,**kwargs):raise AssertionError('Offline workflow attempted network')
    monkeypatch.setattr(socket.socket,'connect',forbidden)
    monkeypatch.setenv('MERRILLFRONT_MODE','demo')
    with clock.freeze(DAY):
        inputs=fixture(tmp_path/'store',Path(os.environ['MERRILLFRONT_BIN_DIR'])/'finplan-rebalance')
        yield inputs


def test_shared_direct_and_fund_exposure_reaches_finalized_rule_basket(case):
    prices={s:D(10) for s in case.composition_policy.security_classes}
    dates={s:DAY.isoformat() for s in prices}
    proposal=propose(case,prices=prices,quote_dates=dates)
    assert proposal.readiness['optimizer_inputs_ready']
    report=proposal.plan.composition_review['result']
    assert D(report['before']['companies']['cusip-issuer:123456']['actual_usd'])==905
    assert D(report['before']['companies']['cusip-issuer:123456']['target_usd'])==D('544.5')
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


def test_unmatched_stock_expired_sources_and_unselected_policy_are_distinct(case,tmp_path):
    changed=fixture(tmp_path/'changed',case.composition_policy.binary,changed_identifier=True)
    result=readiness(changed)
    assert not result['optimizer_inputs_ready']
    assert any(b['code']=='unidentified_stock' for b in result['blockers'])
    expired=readiness(replace(case,composition_policy=replace(case.composition_policy,today=date(2026,12,2))))
    assert any(b['code']=='source_or_projection_invalid' for b in expired['blockers'])
    unset=readiness(replace(case,composition_policy=replace(case.composition_policy,max_company_drift_weight=None)))
    assert not unset['optimizer_inputs_ready']
    assert any(b['code']=='matching_policy_unselected' for b in unset['blockers'])


def test_a_conflicting_classification_blocks(case):
    policy=replace(case.composition_policy,additional_holdings=(dict(symbol='INVENTED_A',asset_class='Bond',value_usd='10'),))
    assert not readiness(replace(case,composition_policy=policy))['optimizer_inputs_ready']


def test_readiness_exposes_source_age_even_when_refresh_is_recent(case):
    fresh=readiness(case)
    age=[w for w in fresh['warnings'] if w['code']=='source_age']
    assert age and all('source_id' in w['evidence'] and 'age_days' in w['evidence'] for w in age)
    stale=readiness(replace(case, composition_policy=replace(case.composition_policy,today=date(2027,1,2))))
    assert not stale['optimizer_inputs_ready']
    assert any(w['code']=='holdings_stale' for w in stale['warnings'])
    assert any(w['code']=='existing_gate_blocked' for w in stale['warnings'])
    assert 'execution_and_settlement' in stale['warning_assessment']['unassessed_domains']
