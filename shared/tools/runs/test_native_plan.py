from copy import deepcopy

import pytest

from tools.runs.native_plan import summarize


def row():
    def observation(months, planned, paid, wealth, essential):
        return dict(lifespan_months=months, essential_shortfall_usd=sum(p['shortfall_usd'] for p in essential),
            flexible_planned_usd=planned, flexible_paid_usd=paid, terminal_wealth_usd=wealth,
            details=dict(essential_periods=essential))
    return dict(path_outcomes=dict(worlds=dict(evaluation_date='2026-12-05'),paths=[
        dict(world_id=991,observation=observation(2,40,10,100,[
            dict(month=0,need_usd=100,shortfall_usd=2),dict(month=1,need_usd=1000,shortfall_usd=0)])),
        dict(world_id=992,observation=observation(0,0,0,300,[]))]))


def test_native_plan_uses_lived_years_and_pools_the_flexible_budget():
    result=summarize([row()],[991,992])
    assert result['ess']==50. # December's 2% shortfall is not diluted by January.
    assert result['flex']==25.
    assert result['flex_statistic']=='flexible_paid_over_planned_all_paths'
    assert result['terminal_wealth_usd']['p50']==200.
    assert result['paths']==2 and result['detail'] is None
    assert result['unavailable_details']==['gift_per_child','housing_choice_probabilities']


def test_native_plan_missing_detail_is_unavailable_not_zero_and_roster_is_complete():
    original=row()
    changed=deepcopy(original)
    changed['path_outcomes']['paths'][0]['observation']['details']['essential_periods']=None
    changed['path_outcomes']['paths'][0]['observation']['flexible_planned_usd']=0
    changed['path_outcomes']['paths'][0]['observation']['flexible_paid_usd']=0
    result=summarize([changed],[991,992])
    assert result['flex'] is None and result['ess'] is None
    for worlds in ([991],[992,991],[991,992,993]):
        with pytest.raises(ValueError,match='roster'): summarize([original],worlds)


def test_singleton_baseline_rechecks_retained_hold_audit(tmp_path, monkeypatch):
    from tools.runs import native_plan as plan

    inputs = dict(reference='baseline', selected=['life'], inputs_id='inputs',
                  jobs=[dict(life='life')], request=dict(candidates=[dict(id='baseline')]))
    binding = dict(phase='synthetic', content_sha256='binding', batches=[[991, 992]],
                   world_ids=[991, 992], jobs=[dict(folder='run', life='life', designs={})])
    audit = dict(status='pass', files_sha256={'score.jsonl': 'original'})
    completed = dict(kind='selected_life_joint_outcomes', binding_sha256='binding', inputs_id='inputs',
                     outcomes={'life': {}}, baseline_audits={'life': [dict(audit=deepcopy(audit), packet_sha256='verified')]})
    case = tmp_path, binding, inputs, completed
    monkeypatch.setattr(plan.native_jobs, 'bound', lambda path: case[:3])
    monkeypatch.setattr(plan, 'read_sealed', lambda path: completed)
    monkeypatch.setattr(plan.native_jobs, 'validate_job', lambda *args: {})
    admitted = [dict(provenance=dict(decision=dict(joint_intervention=dict(set_sha256='set'))))]
    monkeypatch.setattr(plan.batches, 'compatible_receipt', lambda *args: None)
    monkeypatch.setattr(plan.native_jobs.joint_native, 'template', lambda *args: {})
    monkeypatch.setattr(plan.native_jobs.joint_native, 'export', lambda *args: {'content_sha256': 'verified'})
    monkeypatch.setattr(plan.native_jobs, 'rows', lambda path:
                        [dict(row(), opening_trade={'id': 'baseline'})] if path.name == 'score.jsonl' else admitted)

    def check(directory, design, validation):
        assert design['reference'] == 'hold' and design['candidate'] == 'baseline'
        return audit

    monkeypatch.setattr(plan.native_audit, 'audit', check)
    assert plan.from_case(case, 'baseline')['life']['paths'] == 2
    audit['files_sha256']['score.jsonl'] = 'altered'
    with pytest.raises(ValueError, match='changed after scoring'):
        plan.from_case(case, 'baseline')
    inputs['request']['candidates'].append({'id': 'other'})
    with pytest.raises(ValueError, match='Missing paired designs'):
        plan.from_case(case, 'baseline')


def test_implicit_hold_only_admitted_as_an_empty_baseline_audit_control():
    from tools.comparison import native
    request = dict(candidates=[dict(id='baseline')])
    design = dict(reference='hold', candidate='baseline', request=request, world_ids=[1, 2])
    trade = dict(id='hold', request_sha256=native.digest(request),
                 candidate=dict(id='hold', sales=[], buys=[], fees_usd=0., cash_topup_usd=0.))
    receipt = dict(futures=dict(seed_digest=native.seed_digest([1, 2]), seed_count=2),
                   decision=dict(strategy='conditional-plan', opening_trade=trade))
    with pytest.raises(ValueError, match='unexpected'):
        native.check_receipt(receipt, design)
    design['audit_baseline'] = True
    native.check_receipt(receipt, design)
    trade['candidate']['fees_usd'] = 1.
    with pytest.raises(ValueError, match='frozen basket'):
        native.check_receipt(receipt, design)
