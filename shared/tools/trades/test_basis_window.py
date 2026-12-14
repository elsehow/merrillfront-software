from copy import deepcopy

import pytest

from tools.comparison.execution_tax import canadian_blocker_source
from . import native_tax_evidence as evidence
from .test_native_tax_evidence import sourced_blocker, fixture, change


def blocker():
    value = sourced_blocker()
    value['reason'] = 'unsupported_basis_recipient_or_ownership_change'
    source = value['source']
    position = dict(member=source['member'], account=source['account'], lot=source['lot'],
                    native_units='5', property_shares='5')
    value['basis_window'] = dict(modeled=dict(source_transaction=12, property=value['property'],
        disposed_property_shares='10', accounts=[source['account']], requested_from='2026-11-01',
        through='2026-12-31', checkpoint_date='2026-10-02', observed_from='2026-11-01',
        acquisitions=[dict(position, transaction=13, at='2026-12-02')],
        closing_positions=[position], closing_point={'After':15},
        pool_reductions_after_sale=[14], ownership_changes=[]), prefixes={}, reported=[])
    return value


def test_native_basis_observation_survives_reader_without_admitting_treatment(tmp_path):
    case = fixture(tmp_path)
    def block(rows):
        rows[0]['canadian_finalization']['closed_unresolved_sales'] = 1
        rows[0]['canadian_finalization_blocker'] = blocker()
        rows[0]['canadian_property_blockers'] = [dict(pending_sales=1, first=blocker())]
    change(case, block)
    before = blocker()
    canadian_blocker_source(before)
    assert before == blocker()
    result = evidence.inspect({'exploration':case})
    reason = result['property_unresolved_sale_reasons'][before['reason']]
    assert reason['first']['basis_window'] == before['basis_window']
    assert reason['uncertainty_class'] == 'tax_rule'
    assert result['blockers'] == ['Native Canadian loss accounting has unresolved closed sales.']
    assert not result['certifies_tax_scope']


def test_observed_retirement_custody_keeps_tax_treatment_unresolved(tmp_path):
    value = blocker()
    value['reason'] = 'non_taxable_replacement_treatment_unresolved'
    model = value['basis_window']['modeled']
    retirement = '00000000-0000-0000-0000-000000000009'
    model['accounts'].append(retirement)
    model['non_taxable_accounts'] = [retirement]
    model['acquisitions'][0]['account'] = retirement
    model['closing_positions'][0]['account'] = retirement
    canadian_blocker_source(value)
    case = fixture(tmp_path)
    def apply(rows):
        rows[0]['canadian_finalization']['closed_unresolved_sales'] = 1
        rows[0]['canadian_finalization_blocker'] = value
        rows[0]['canadian_property_blockers'] = [dict(pending_sales=1, first=value)]
    change(case, apply)
    report = evidence.inspect({'exploration': case})
    group = report['property_unresolved_sale_reasons'][value['reason']]
    assert group['uncertainty_class'] == 'tax_rule'
    assert group['first']['basis_window']['modeled']['non_taxable_accounts'] == [retirement]
    assert report['blockers'] == ['Native Canadian loss accounting has unresolved closed sales.']
    for invalid in [[retirement, retirement], [value['source']['account']],
                    ['00000000-0000-0000-0000-000000000010'], 'unknown']:
        changed = deepcopy(value)
        changed['basis_window']['modeled']['non_taxable_accounts'] = invalid
        with pytest.raises(ValueError, match='invalid blocker basis window'):
            canadian_blocker_source(changed)


@pytest.mark.parametrize('mutate', [
    lambda b: b.update(source=None),
    lambda b: b.update(reason='missing_declared_property_scope'),
    lambda b: b['basis_window']['modeled'].update(source_transaction=13),
    lambda b: b['basis_window']['modeled'].update(property='another'),
    lambda b: b['basis_window']['modeled'].update(accounts=[]),
    lambda b: b['basis_window']['modeled'].update(observed_from='2026-10-01'),
    lambda b: b['basis_window']['modeled'].update(closing_point={'After':11}),
    lambda b: b['basis_window']['modeled'].update(pool_reductions_after_sale=[12]),
    lambda b: b['basis_window']['modeled'].update(ownership_changes=[16]),
    lambda b: b['basis_window']['modeled']['acquisitions'][0].update(native_units='NaN'),
    lambda b: b['basis_window']['modeled']['acquisitions'][0].update(at='2027-01-01'),
    lambda b: b['basis_window']['modeled']['acquisitions'][0].update(transaction=True),
    lambda b: b['basis_window']['modeled']['closing_positions'][0].update(account='00000000-0000-0000-0000-000000000009'),
    lambda b: b['basis_window']['modeled']['closing_positions'].append(deepcopy(b['basis_window']['modeled']['closing_positions'][0])),
    lambda b: b['basis_window'].update(prefixes=[]),
])
def test_mismatched_native_observations_are_rejected(mutate):
    value = blocker()
    mutate(value)
    with pytest.raises(ValueError, match='invalid blocker basis window'):
        canadian_blocker_source(value)


def test_reported_prefix_keeps_missing_history_explicit():
    value = blocker()
    window = value['basis_window']
    model = window['modeled']
    model.update(checkpoint_date='2026-11-15', observed_from='2026-11-15')
    account = value['source']['account']
    window['prefixes'] = {account:dict(report=None, gaps=[{'reason':'missing_report'}])}
    canadian_blocker_source(value)
    window['prefixes'][account]['gaps'] = []
    with pytest.raises(ValueError, match='invalid blocker basis window'):
        canadian_blocker_source(value)

    window['prefixes'][account]['report'] = dict(from_='2026-01-01', through='2026-11-15',
        statement_sha256='a'*64, positions_sha256='b'*64)
    report = window['prefixes'][account]['report']
    report['from'] = report.pop('from_')
    window['reported'] = [dict(account=account, member=value['source']['member'], trade_id='source-123',
        at='2026-11-14', native_units='2', property_shares='2')]
    canadian_blocker_source(value)
    window['reported'][0]['at'] = '2026-11-16'
    with pytest.raises(ValueError, match='invalid blocker basis window'):
        canadian_blocker_source(value)


def test_lineage_of_acquisitions_and_closing_lots_is_read():
    value = blocker()
    model = value['basis_window']['modeled']
    model['acquisitions'][0]['held'] = '5'
    model['closing_positions'][0]['origin'] = model['closing_positions'][0]['lot']
    canadian_blocker_source(value)
    model['closing_positions'][0]['origin'] = None
    canadian_blocker_source(value)
    model['acquisitions'][0]['held'] = '6'
    with pytest.raises(ValueError, match='invalid blocker basis window'):
        canadian_blocker_source(value)


def test_owner_direction_is_retained_without_inventing_it_for_old_receipts():
    value = blocker()
    canadian_blocker_source(value)
    assert 'ownership_transfers' not in value['basis_window']['modeled']
    model = value['basis_window']['modeled']
    model['ownership_changes'] = [14]
    model['ownership_transfers'] = [dict(transaction=14, at='2026-12-03',
        from_='00000000-0000-0000-0000-000000000009', to=value['source']['member'])]
    transfer = model['ownership_transfers'][0]
    transfer['from'] = transfer.pop('from_')
    before = deepcopy(value)
    canadian_blocker_source(value)
    assert value == before
    for scope in [dict(kind='taxable_pool_carry'),
                  dict(kind='observed_account_retitle', account='00000000-0000-0000-0000-000000000008')]:
        changed = deepcopy(value)
        changed_model = changed['basis_window']['modeled']
        changed_model['ownership_transfers'][0]['scope'] = scope
        if 'account' in scope:
            changed_model['accounts'].append(scope['account'])
            changed_model['non_taxable_accounts'] = [scope['account']]
        retained = deepcopy(changed)
        canadian_blocker_source(changed)
        assert changed == retained
    for scope in [None, {}, dict(kind='unknown'), dict(kind='taxable_pool_carry', account=transfer['to']),
                  dict(kind='observed_account_retitle'),
                  dict(kind='observed_account_retitle', account=value['source']['account'])]:
        changed = deepcopy(value)
        changed['basis_window']['modeled']['ownership_transfers'][0]['scope'] = scope
        with pytest.raises(ValueError, match='invalid blocker basis window'):
            canadian_blocker_source(changed)
    for key, invalid in [('transaction', 13), ('from', transfer['to']),
                         ('to', 'unknown'), ('at', '2027-01-01')]:
        changed = deepcopy(value)
        changed['basis_window']['modeled']['ownership_transfers'][0][key] = invalid
        with pytest.raises(ValueError, match='invalid blocker basis window'):
            canadian_blocker_source(changed)
    for invalid in [[], [transfer, transfer], None]:
        changed = deepcopy(value)
        changed['basis_window']['modeled']['ownership_transfers'] = invalid
        with pytest.raises(ValueError, match='invalid blocker basis window'):
            canadian_blocker_source(changed)
