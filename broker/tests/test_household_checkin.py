"""Household check-in regression cases use invented balances, budgets and policy callbacks."""
from datetime import date
from decimal import Decimal as D
import io

import pytest

from tools.household_review import check_in, current_inputs, monthly_totals, save_inputs


def example(day=date(2030, 1, 31)):
    s = dict(as_of=day,fx=D('.8'),cash=D(200),total=D(1000),equity=D(650),
             funding_bonds=D(60),review_months=[1,7],policy_start=date(2029,12,1),stale=False,
             material_fraction=D('.05'),budget=lambda _: (D(50),D(50)),payout_per_month=D(0),
             tax_due=date(2030,2,20),tax_cad=D(100),broker_date=day,outside_date=day,exception_month='')
    def spend(cash,bonds,cpi):
        gap=max(0,100*cpi-cash)
        return dict(household_cash_floor_usd=100*cpi,taxable_bond_sale_usd=min(bonds,gap),
                    shortfall_for_taxable_lot_review_usd=max(0,gap-bonds))
    p=dict(spending=spend,allocation=lambda day,eq,total,early:dict(action='hold',weight=eq/total),
           withdrawal=lambda *_:dict(action='skip_distribution'))
    return s,p


def test_reconcile_cash_before_allocation_and_charge_dated_cost_once():
    s,p=example(date(2030,2,10))
    values=dict(changes=[dict(kind='spending',currency='CAD',amount='125',note='repair',once='2030-02-14',start='',end='')],
                instalments='50')
    r=check_in(s,values,p)
    assert r['forecast'][0]['cash']==60 and r['first_gap']=='2030-02'
    assert r['funding']['taxable_bond_sale_usd']==40
    assert not r['opening']['taxable_bond_sale_usd']
    assert r['scheduled'] and r['allocation']['weight']==D('.65')
    s['cash']=D(10)
    assert check_in(s,values,p)['allocation']['action']=='reconcile_funding_first'
    assert not check_in(s,dict(last_reviewed='2030-01-31'),p)['scheduled']


def test_windows_missing_are_distinct_from_zero_and_changes_can_end():
    s,p=example()
    rows='month,currency,net_income,spending,usd_per_unit\n2030-01,CAD,100,0,0.75\n'
    data=monthly_totals(io.BytesIO(rows.encode()),s)
    r=check_in(s,data|dict(changes=[dict(start='2030-02',end='2030-03',note='help',kind='spending',
                                         amount='20',currency='USD')]),p)
    assert [x['actual'] for x in r['comparisons']]==[75,0,None,None]
    assert not r['missing'] and r['unresolved']
    assert [x['spending'] for x in r['forecast'][:3]]==[70,70,50]
    s['stale']=True
    assert check_in(s,dict(early=True),p)['verdict']=='Update the account balances'


def test_reading_does_not_save_and_stale_edits_are_refused(tmp_path):
    snapshot, policy = example()
    values, revision = current_inputs(tmp_path, snapshot)
    check_in(snapshot, values, policy)
    assert not (tmp_path / 'current.json').exists()
    save_inputs(tmp_path, snapshot, values, revision)
    with pytest.raises(ValueError, match='Another check-in'):
        save_inputs(tmp_path, snapshot, {**values, 'early': True}, revision)
    assert current_inputs(tmp_path, snapshot)[0] == values


def test_unposted_bill_changes_allocation_and_is_charged_only_once():
    s,p=example()
    values=dict(changes=[dict(kind='spending',currency='USD',amount='50',note='bill now',
                              once='2030-01-31',start='',end='')])
    r=check_in(s,values,p)
    assert r['post_cash']==150 and r['allocation']['weight']==D(650)/950
    assert r['forecast'][0]['cash']==70


def test_matching_totals_allow_hold_and_do_not_infer_a_recurring_change():
    s,p=example(date(2030,3,14))
    actual=dict(income='100',spending='100',income_currency='USD',spending_currency='USD')
    r=check_in(s,dict(YTD=actual,last_reviewed='2030-01-31'),p)
    assert r['verdict']=='On track for this cash forecast. No trades.'
    actual['spending']='120'
    changed=check_in(s,dict(YTD=actual,last_reviewed='2030-01-31'),p)
    assert changed['unresolved'] and r['forecast']==changed['forecast']


def test_new_reporting_month_clears_old_totals_but_keeps_dated_changes(tmp_path):
    s,_=example()
    v,rev=current_inputs(tmp_path,s)
    v.update(YTD={'spending':'15'},early=True,explained=True,changes=[{'note':'planned'}])
    save_inputs(tmp_path,s,v,rev)
    s['as_of']=date(2030,2,28)
    v,_=current_inputs(tmp_path,s)
    assert 'YTD' not in v and 'early' not in v and 'explained' not in v
    assert v['changes']==[{'note':'planned'}]


def test_cash_sheet_import_excludes_partial_month_and_keeps_mixed_income_separate():
    from tools.household_review.cash_sheet import parse_sheet
    import pytest
    s,_=example(date(2030, 2, 19))
    s['cash_sheet']=dict(title='Cash',currency='USD',date='Month',spending_parts=['A','B','Both'],
                         outflow='Spent',income_columns=['A gross','B net'])
    raw=b',,,,,,\nMonth,A,B,Both,Spent,A gross,B net\n1/1/2030,$ 10,$ -,$ 50,$ 60,90,40\n2/1/2030,1,2,3,6,7,8\n'
    windows, receipt=parse_sheet(raw,s)
    assert windows=={'YTD':dict(spending='60',spending_currency='USD')}
    assert receipt['totals']['YTD']['B net']=='40'
    s['cash_sheet']['spending_recorded_months_later'] = 1
    lagged, receipt = parse_sheet(raw, s)
    assert lagged['YTD']['spending'] == '6'
    assert receipt['totals']['YTD']['B net'] == '40'
    with pytest.raises(ValueError,match='reconcile'):
        parse_sheet(raw.replace(b'$ 60',b'$ 80'),s)


def test_dated_receipt_is_counted_once_outside_work_income():
    s,p=example(date(2030,2,1))
    s['dated_receipts']=[(date(2030,1,15),D(20)),(date(2030,2,15),D(20))]
    r=check_in(s,{},p)
    assert sum(m['other_receipts'] for m in r['forecast'])==20
    assert r['forecast'][0]['cash']==140
    s['as_of']=date(2030,2,15)
    assert sum(m['other_receipts'] for m in check_in(s,{},p)['forecast'])==0


def test_unresolved_tax_basis_exposes_future_funding_need_until_an_estimate_is_entered():
    s,p=example()
    s['tax_high_cad']=D(200)
    r=check_in(s,{},p)
    assert r['sensitivity_gap']==60 and not r['first_gap']
    assert 'tax estimate' in r['verdict']
    assert check_in(s,{'tax_estimate':'100'},p)['sensitivity_gap'] is None


def test_lifetime_evidence_is_dated_and_recurring_changes_prompt_review():
    s, p = example()
    s['lifetime'] = dict(as_of='2029-02-28', paths=20, full=16, gift=18)
    normal = check_in(s, {}, p)['lifetime']
    assert normal['next_review'] == '2030-02' and 'baseline' in normal['status']
    assert 'Update' in check_in(s, {'life_change': True}, p)['lifetime']['status']
    change = dict(note='hours', kind='income', currency='USD', amount='-4', start='2030-03')
    recurring = check_in(s, {'changes': [change]}, p)['lifetime']
    assert 'Update' in recurring['status'] and recurring['full'] == normal['full']
    s['lifetime'].update(balance_reference_real=D(1300), balance_alert_fraction=D('.1'))
    assert 'portfolio assets fell' in check_in(s, {}, p)['lifetime']['status']
    del s['lifetime']['balance_reference_real']
    s['lifetime']['as_of'] = '2029-01-31'
    assert 'Update' in check_in(s, {}, p)['lifetime']['status']


def test_unresolved_household_comparison_is_visible_and_cannot_close_review(tmp_path):
    snapshot, policy = example()
    comparison = dict(action='household_comparison', selected=None,
                      verdict='Household rebalance pending review', readiness_issues=['Frozen quotes expired'],
                      candidates={'taxable_only': {'unavailable': 'Quote required', 'taxable_equity_target': D('.67')}})
    policy['allocation'] = lambda *_: comparison
    store = tmp_path/'saved'
    values, revision = current_inputs(store, snapshot)
    assert check_in(snapshot, values, policy)['allocation'] == comparison
    with pytest.raises(ValueError, match='Finish the household allocation comparison'):
        save_inputs(store, snapshot, values, revision, complete_with=policy)
    assert not (store/'current.json').exists()


def test_completed_comparison_retains_selected_trades_and_alternatives(tmp_path):
    snapshot, policy = example()
    policy['allocation'] = lambda *_: dict(
        action='household_comparison', selected='sheltered_only', verdict='Rebalance in the sheltered accounts.',
        candidates=dict(sheltered_only=dict(sheltered=[dict(account=dict(name='Example plan'), sell='AAA',
                                                             buy='BBB', usd=D(25))]),
                        taxable_only=dict(unavailable='Example alternative')))
    values, revision = current_inputs(tmp_path, snapshot)
    report = check_in(snapshot, values, policy)
    allocation = report['allocation']
    selected = allocation['candidates'][allocation['selected']]
    assert selected['sheltered'][0]['account']['name'] == 'Example plan'
    assert allocation['candidates']['taxable_only']['unavailable'] == 'Example alternative'
    save_inputs(tmp_path, snapshot, values, revision, complete_with=policy)
    assert current_inputs(tmp_path, snapshot)[0]['last_reviewed'] == str(report['due'])


def test_off_cycle_timing_uses_fresh_post_cash_weight_and_keeps_schedule():
    s, policy = example(date(2030, 4, 12))
    s['equity_band'] = ('.60', '.65')
    values = {'last_reviewed':'2030-01-31'}
    for equity in (600,650):
        s['equity'] = D(equity)
        report = check_in(s,values,policy)
        assert report['allocation']['action']=='no_scheduled_review'
        assert report['allocation_timing']['outside_band'] is False
    for equity in (599,651):
        s['equity'] = D(equity)
        report = check_in(s,values,policy)
        assert report['allocation']['weight']==D(equity)/1000
        assert report['allocation_timing']['outside_band'] and not report['scheduled']
    s['equity'] = D(650)
    bill = dict(kind='spending',currency='USD',amount='10',note='repair',once='2030-04-12',start='',end='')
    report = check_in(s,dict(values,changes=[bill]),policy)
    assert report['allocation']['weight']==D(650)/990
    assert report['allocation_timing']['outside_band']
    s['equity'] = D(651)
    s['stale'] = True
    report = check_in(s,values,policy)
    assert report['allocation']['action']=='no_scheduled_review'
    assert 'Refresh' in report['allocation_timing']['message']


def test_stale_balances_cannot_close_a_due_review(tmp_path):
    snapshot, policy = example()
    snapshot['stale'] = True
    values, revision = current_inputs(tmp_path, snapshot)
    with pytest.raises(ValueError, match='needs current balances'):
        save_inputs(tmp_path, snapshot, values, revision, complete_with=policy)
    assert not (tmp_path / 'current.json').exists()


def test_dated_comparison_can_be_read_but_cannot_close_a_stale_review(tmp_path):
    snapshot, policy = example()
    snapshot.update(stale=True, equity_band=('.50', '.60'), equity_target='.55')
    policy['dated_allocation_preview'] = True
    values, revision = current_inputs(tmp_path, snapshot)
    report = check_in(snapshot, values, policy)
    assert report['allocation']['weight'] == D('.65')
    assert report['allocation_timing']['drift_percentage_points'] == 10
    assert 'Refresh' in report['allocation_timing']['message']
    with pytest.raises(ValueError, match='needs current balances'):
        save_inputs(tmp_path, snapshot, values, revision, complete_with=policy)
    assert not (tmp_path / 'current.json').exists()
