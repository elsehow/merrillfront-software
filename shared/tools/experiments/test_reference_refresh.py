"""Native receipt transport only: no forecast or monetary conversion in Python."""
from copy import deepcopy

import pytest

from tools.comparison.native import reference_declaration, reference_completion, check_reference_completion


def receipt():
    policy = dict(accounted_reference=True, own=dict(income=[0]), assumptions=dict(gamma=.79))
    household = dict(inputs_sha256='a'*64, declared_inputs_sha256='b'*64, evaluation_date='2026-10-05')
    original = dict(schema_version=2, engine={'id':'synthetic'}, adopted_household=household,
        accounting_and_execution={'tax':'nominal'}, policy=policy, tax_mode='tax-aware',
        reference_scope='adopted_opening_before_proposed_trades',
        control_world={'kind':'native_accounted_deterministic_control_v1'},
        marked_opening=dict(source_revision='c'*64, cash_usd=2000, lots=[dict(symbol='VTI',value_usd=1000,basis_usd=700)]))
    declared = dict(input_sha256='d'*64, inputs=deepcopy(original), reference_worlds_generated=0, scoring_futures_used=False)
    current = deepcopy(original)
    current['adopted_household']['inputs_sha256'] = 'e'*64
    current['marked_opening']['source_revision'] = 'f'*64
    current['marked_opening']['lots'][0]['value_usd'] = 800
    refresh = dict(schema_version=1, kind='same_date_quote_reference_refresh',
        source=dict(path='/synthetic/reference.json', sha256='1'*64), original_input_sha256='d'*64,
        observation_sha256='2'*64, current_input_sha256='3'*64, current_inputs=current,
        coordinates=dict(original_month='2026-10',current_month='2026-10',current_usd_per_original_usd=1),
        reference_worlds_constructed_this_evaluation=0, scoring_futures_used=False)
    completed = dict(declared, reference_worlds_generated=1, observation_sha256='2'*64, months=1)
    return dict(engine=original['engine'], household=current['adopted_household'],
        binding=original['accounting_and_execution'], scoring=dict(tax_mode='tax-aware'),
        decision=dict(params=policy,accounted_reference=declared,reference_refresh=refresh),
        accounted_reference=completed)


def test_original_forecast_and_current_household_have_distinct_bound_identities():
    value = receipt()
    assert reference_declaration(value)['inputs']['adopted_household'] != value['household']
    assert reference_completion(value)['observation_sha256'] == '2'*64
    row = dict(accounted_reference=value['accounted_reference'], reference_refresh=value['decision']['reference_refresh'])
    check_reference_completion(row, value)
    with pytest.raises(ValueError, match='refresh output'):
        check_reference_completion(dict(row, reference_refresh=None), value)


@pytest.mark.parametrize('change', ['date', 'basis', 'cash', 'policy', 'engine', 'inflation', 'observations', 'household', 'dropped'])
def test_refresh_cannot_hide_changed_contracts_or_forecast_observations(change):
    value = receipt()
    refresh = value['decision']['reference_refresh']
    current = refresh['current_inputs']
    if change == 'date': current['adopted_household']['evaluation_date'] = '2026-11-05'
    elif change == 'basis': current['marked_opening']['lots'][0]['basis_usd'] += 1
    elif change == 'cash': current['marked_opening']['cash_usd'] += 1
    elif change == 'policy': current['policy']['assumptions']['gamma'] = .9
    elif change == 'engine': current['engine']['id'] = 'changed'
    elif change == 'inflation': refresh['coordinates']['current_usd_per_original_usd'] = 1.1
    elif change == 'observations': refresh['observation_sha256'] = '4'*64
    elif change == 'household': value['household'] = dict(value['household'],inputs_sha256='5'*64)
    elif change == 'dropped': value['decision'].pop('reference_refresh')
    with pytest.raises(ValueError): reference_completion(value)
