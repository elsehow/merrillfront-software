from copy import deepcopy
import json

import pytest

from . import native_model_scope as m, recommendation
from .test_recommendation import prepared
from .test_native_tax_evidence import change, inherited_loss


def scope():
    # Transport fixture. Native contract eligibility has separate Rust tests.
    return dict(schema_version=1, contract=m.CONTRACT, supported=True, blockers=[],
                assumptions=['declared_fund_histories_and_prefixes_are_proxies'],
                required_evidence=list(m.EVIDENCE), certifies_tax_law=False,
                certifies_market_prediction=False, recommendation_authority=False, execution_authority=False)


def scoped_rows(path):
    rows = [json.loads(line) for line in path.read_text().splitlines()]
    for row in rows:
        binding = row['provenance']['binding']
        binding['investment_accounting']['tax_reference_validated'] = False
        binding['investment_accounting']['limitations'] = ['tax_reference_validation_pending']
        binding['model_scope'] = scope()
    path.write_text(''.join(json.dumps(row)+'\n' for row in rows))
    return rows


def test_scoped_model_keeps_assumptions_in_shared_publication_without_blanket_certification(tmp_path, monkeypatch):
    context, saved, search, validation, review, _ = prepared(tmp_path, monkeypatch)
    rows = scoped_rows(validation)
    record = recommendation.prepare('plan', search, review, expected_selection_id=saved_id(saved))
    model = record['model_review']
    assert not model['blockers'] and model['assumptions'] == scope()['assumptions']
    assert list(model['native_scopes'].values()) == [scope()]
    assert model['certifies_tax_law'] is model['certifies_market_prediction'] is False
    assert all(row['provenance']['binding']['investment_accounting']['tax_reference_validated'] is False for row in rows)
    recommendation.publish('plan', record)
    assert recommendation.current('plan', context, saved)['model_review'] == model


def saved_id(saved):
    return recommendation.allocation.selection_id(saved)


@pytest.mark.parametrize('failure', ['missing_history', 'inheritance', 'unsupported_mechanic'])
def test_scoped_support_cannot_erase_actual_path_or_mechanics_failure(tmp_path, monkeypatch, failure):
    _, saved, search, validation, review, _ = prepared(tmp_path, monkeypatch)
    rows = scoped_rows(validation)
    if failure == 'unsupported_mechanic':
        rows[0]['provenance']['binding']['model_scope'].update(supported=False, blockers=['new_unsupported_rule'])
        validation.write_text(''.join(json.dumps(row)+'\n' for row in rows))
        message = 'new_unsupported_rule'
    else:
        case = recommendation.native_choice.load_run(search/'scout')
        if failure == 'inheritance':
            change(case, lambda rows: rows[0].update(unresolved_inherited_losses=[inherited_loss()]), arm='hold')
            message = 'after inheritance'
        else:
            change(case, lambda rows: rows[0]['canadian_finalization'].update(closed_unresolved_sales=1), arm='higher')
            message = 'unresolved closed sales'
    with pytest.raises(ValueError, match='Cannot publish this model:.*'+message):
        recommendation.prepare('plan', search, review, expected_selection_id=saved_id(saved))
    assert not (tmp_path/'recommendation.json').exists()


@pytest.mark.parametrize('mutate', [
    lambda s:s.update(contract='unknown'), lambda s:s.update(schema_version=True),
    lambda s:s.update(supported=1), lambda s:s.update(supported=False),
    lambda s:s.update(blockers=['unresolved']), lambda s:s.update(assumptions=[]),
    lambda s:s.update(assumptions=['same','same']), lambda s:s.update(assumptions=['z','a']),
    lambda s:s.update(required_evidence=m.EVIDENCE[:-1]), lambda s:s.update(execution_authority=True),
    lambda s:s.update(certifies_tax_law=True), lambda s:s.update(certifies_market_prediction=True),
    lambda s:s.update(recommendation_authority=True), lambda s:s.update(extra=True),
])
def test_unknown_or_overclaimed_native_scope_cannot_acquire_authority(mutate):
    value = scope(); mutate(value)
    with pytest.raises(ValueError, match='Native model scope'):
        m.read(dict(provenance=dict(binding=dict(model_scope=value))))


def test_empty_evidence_and_old_false_flags_still_block():
    assert recommendation.accounting_blockers({})
    row = dict(provenance=dict(binding=dict(market_inputs=dict(calibration_validated=False),
                                          investment_accounting=dict(tax_reference_validated=False))))
    before = deepcopy(row)
    assert len(m.review([row])['blockers']) == 2
    assert row == before
