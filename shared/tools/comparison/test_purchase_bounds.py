from copy import deepcopy
import pytest
from tools.comparison.purchase_bounds import validate


def fixture():
    return dict(reason='incomplete_replacement_evidence', missing_history={}, source={'gain': '-100'},
                missing_purchase_bounds=dict(scope='current_recorded_loss_and_closing_ownership_only',
                    minimum_denied_nominal_cad='10', maximum_denied_nominal_cad='30', observed_acquisitions='1'))


def test_reading_bounds_does_not_promote_incomplete_evidence_or_change_amounts():
    value = fixture(); before = deepcopy(value)
    validate(value)
    assert value == before
    validate({})  # Older exports remain readable.
    value['missing_purchase_bounds']['minimum_denied_nominal_cad'] = '30'
    validate(value)  # A collapsed denial range still carries incomplete-history scope.


def test_native_decimal_precision_is_preserved_without_context_rounding():
    value = fixture()
    amount = '1.0000000000000000000000000001'
    value['source']['gain'] = '-' + amount
    value['missing_purchase_bounds'].update(
        minimum_denied_nominal_cad=amount, maximum_denied_nominal_cad=amount)
    validate(value)
    value['missing_purchase_bounds']['maximum_denied_nominal_cad'] = '1.0000000000000000000000000002'
    with pytest.raises(ValueError):
        validate(value)


@pytest.mark.parametrize('change', ['scope', 'missing_history', 'reason', 'source_gain', 'order',
                                   'negative', 'overflow', 'nan', 'float', 'quantity', 'extra'])
def test_forged_or_unscoped_bounds_reject(change):
    value = fixture(); bounds = value['missing_purchase_bounds']
    if change == 'scope': bounds['scope'] = 'household_welfare'
    elif change == 'missing_history': del value['missing_history']
    elif change == 'reason': value['reason'] = 'ready'
    elif change == 'source_gain': value['source']['gain'] = '0'
    elif change == 'order': bounds['minimum_denied_nominal_cad'] = '31'
    elif change == 'negative': bounds['minimum_denied_nominal_cad'] = '-1'
    elif change == 'overflow': bounds['maximum_denied_nominal_cad'] = '101'
    elif change == 'nan': bounds['observed_acquisitions'] = 'NaN'
    elif change == 'float': bounds['maximum_denied_nominal_cad'] = 30.
    elif change == 'quantity': bounds['observed_acquisitions'] = '-1'
    elif change == 'extra': bounds['verified'] = True
    with pytest.raises(ValueError): validate(value)
