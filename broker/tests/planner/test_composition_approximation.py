"""Invented conditional report; not a back door into verified readiness."""
from datetime import date
from decimal import Decimal
from pathlib import Path
from types import SimpleNamespace
import json
import os
import pytest
from src.planner.composition_approximation import run,inputs
from src.planner.composition_workflow import readiness
from src.planner.optimizer.composition import configured_policy,validate_review


def case():
    scenario=dict(stock_rows={'VT':[dict(group='A',amount='1'),dict(group='B',amount='1')]},
        direct={'A':'A','B':'B'},assumptions=['Invented physical-stock-only demonstration'])
    fixture=dict(fixture_provenance={'description':'Independently invented'},allocation=dict(equity='1',bond='0',reit='0',cash='0'),
        holdings=[dict(symbol='A',asset_class='Equity',value_usd='800'),dict(symbol='B',asset_class='Equity',value_usd='200'),
                  dict(symbol='CASH',asset_class='Cash',value_usd='0')])
    return scenario,fixture


def test_conditional_report_uses_existing_optimizer_and_keeps_bound_meaning(tmp_path,monkeypatch):
    import socket
    monkeypatch.setattr(socket.socket,'connect',lambda *a,**k:pytest.fail('Unexpected network'))
    monkeypatch.setenv('MERRILLFRONT_MODE','demo')
    scenario,fixture=case();binary=Path(os.environ['MERRILLFRONT_BIN_DIR'])/'finplan';day=date(2026,10,30)
    result=run(scenario,fixture,binary=binary,destination=tmp_path/'report',today=day,band='.1')
    assert result.composition_review['packet']['analysis_only']
    codes={w['code'] for w in result.composition_review['warnings']}
    assert {'analysis_only','taxes_omitted','costs_omitted','minimum_turnover_objective','error_bound_incomplete'} <= codes
    review=result.composition_review['result'];assert review['within_band']
    assert Decimal(review['before']['portfolio_usd'])==1000
    assert Decimal(review['after']['portfolio_usd'])==1000
    assert result.sells and result.buys
    stress=json.loads((tmp_path/'report/sensitivity.json').read_text())
    assert stress[0]['improvement_survives_assumed_bound']
    assert not json.loads((tmp_path/'report/summary.json').read_text())['original_portfolio_economics_verified']
    data=inputs(scenario,fixture,binary,day,'.1')
    from src.planner.plan_review import review_plan
    export_review=review_plan(result,data.portfolio,[])
    assert any('Conditional composition analysis cannot be exported' in b
               for b in export_review['export_blockers'])
    with pytest.raises(ValueError,match='offline analysis'):
        readiness(data)
    monkeypatch.setenv('MERRILLFRONT_MODE','private')
    with pytest.raises(ValueError,match='outside demo'):
        validate_review(result,data.portfolio)


def test_scenario_cannot_be_installed_as_application_policy(tmp_path):
    p=tmp_path/'policy.json';p.write_text(json.dumps({'analysis_scenario':case()[0]}))
    with pytest.raises(ValueError,match='cannot set'):
        configured_policy(SimpleNamespace(composition_policy_path=p))
