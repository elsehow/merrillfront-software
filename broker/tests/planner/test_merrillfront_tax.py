"""Native arithmetic transport and tax-year requests for the broker."""
import json
from decimal import Decimal as D
from types import SimpleNamespace

import pytest

from src.planner import merrillfront_tax as tax

from tests.planner.test_joint_tax_model import model


def test_assessment_uses_the_planning_year_even_with_older_brackets():
    from dataclasses import replace
    from datetime import date
    from src.planner import clock
    m = model()
    m = replace(m, profile=replace(m.profile, brackets_year=2026))
    with clock.freeze(date(2029, 1, 1)):
        assert m.year(0, 0, 0)['year'] == 2029
        assert tax.engine_year(m.profile, year=2028, fx_cad_per_usd=m.fx)['year'] == 2028


def test_the_engine_refuses_a_household_without_dates_of_birth():
    from dataclasses import replace
    m = model()
    with pytest.raises(tax.TaxEngineUnavailable, match='date of birth'):
        replace(m, profile=replace(m.profile, members=())).year(0, 0, 0)
    with pytest.raises(tax.TaxEngineUnavailable, match='spouse'):
        replace(m, profile=replace(m.profile, members=m.profile.members[:1])).year(0, 0, 0)


def test_missing_engine_never_falls_back(monkeypatch, tmp_path):
    monkeypatch.setenv('MERRILLFRONT_TAX_BIN', str(tmp_path/'absent'))
    with pytest.raises(tax.TaxEngineUnavailable, match='Build Merrillfront'):
        tax.canadian_loss_bank(D(0), 2026, 2025, {})


def _loss_bank_response(result):
    return {'schema_version': 1, 'engine': 'merrillfront-tax', 'scope': 'canadian_loss_bank',
            'result': result}


@pytest.mark.parametrize('response', [
    _loss_bank_response({'balance': 'NaN'}),
    _loss_bank_response({'balance': '-1.00'}),
    _loss_bank_response({}),
    _loss_bank_response({'balance': 5}),
    {'schema_version': 1, 'engine': 'merrillfront-tax', 'scope': 'evaluate_bridge', 'result': {}},
])
def test_invalid_or_stale_response_is_refused(response, monkeypatch, tmp_path):
    binary = tmp_path / 'engine'
    binary.touch()
    monkeypatch.setenv('MERRILLFRONT_TAX_BIN', str(binary))
    monkeypatch.setattr(tax.subprocess, 'run',
                        lambda *args, **kwargs: SimpleNamespace(stdout=json.dumps(response)))
    with pytest.raises(tax.TaxEngineUnavailable, match='incompatible'):
        tax.canadian_loss_bank(D(1230), 2026, 2024, {2025: D(5)})


def test_decimal_zero_with_large_scale_has_valid_wire_representation():
    assert tax._wire(D('0E-29')) == '0'
    assert tax._wire(D('1E+6')) == '1000000'
    with pytest.raises(ValueError):
        tax._wire(D('NaN'))


def test_the_bank_is_asked_of_the_program_with_the_dated_nets(monkeypatch):
    from src.planner.ca_ledger import bank_before_year
    class Replay:
        yearly = {2025: (D(-20000), D(0)), 2024: (D(100000), D(0))}
        def net_for_year(self, y): return sum(self.yearly[y])
    asked = []
    monkeypatch.setattr(tax, 'canadian_loss_bank', lambda *args: asked.append(args) or D(1))
    assert bank_before_year(D(1000), Replay(), 2026, 2023) == D(1)
    assert asked == [(D(1000), 2026, 2023, {2025: D(-20000), 2024: D(100000)})]


def test_a_refusal_by_the_program_is_its_own_message(monkeypatch, tmp_path):
    import subprocess
    binary = tmp_path / 'engine'
    binary.touch()
    monkeypatch.setenv('MERRILLFRONT_TAX_BIN', str(binary))
    def refuse(*args, **kwargs):
        raise subprocess.CalledProcessError(1, 'engine', stderr='Error: a reason\n')
    monkeypatch.setattr(tax.subprocess, 'run', refuse)
    with pytest.raises(tax.TaxEngineUnavailable, match='finplan-tax: a reason'):
        tax.canadian_loss_bank(D(1), 2026, None, {})


def test_native_result_cache_tracks_executable_and_request(monkeypatch, tmp_path):
    response = json.dumps(_loss_bank_response({'balance': '1.00'}))
    binary = tmp_path / 'engine'
    binary.write_text('revision one')
    monkeypatch.setenv('MERRILLFRONT_TAX_BIN', str(binary))
    calls = []

    def run(*args, **kwargs):
        calls.append(json.loads(kwargs['input']))
        return SimpleNamespace(stdout=response)

    monkeypatch.setattr(tax.subprocess, 'run', run)
    assert tax.canadian_loss_bank(D(0), 2026, 2024, {2025: D(10)}) == D(1)
    assert tax.canadian_loss_bank(D(0), 2026, 2024, {2025: D(10)}) == D(1)
    first = tax.engine_revision()
    assert len(calls) == 1
    assert calls[0] == {'operation': 'canadian_loss_bank', 'opening': '0', 'year': 2026,
                        'assessed_through': 2024, 'dated': [{'year': 2025, 'net': '10'}]}

    tax.canadian_loss_bank(D(0), 2026, 2024, {2025: D(20)})
    assert len(calls) == 2

    binary.write_text('revision two is a new build')
    tax.canadian_loss_bank(D(0), 2026, 2024, {2025: D(10)})
    assert len(calls) == 3
    assert first != tax.engine_revision()


@pytest.mark.parametrize('filing', ['married_filing_separately', 'head_of_household',
                                    'qualifying_surviving_spouse'])
def test_unrepresented_filing_status_is_refused(filing):
    from dataclasses import replace
    with pytest.raises(tax.TaxEngineUnavailable, match='filing status'):
        tax.engine_year(replace(model().profile, filing_status=filing), fx_cad_per_usd=1)


@pytest.mark.parametrize('filing', ['married_filing_separately', 'head_of_household',
                                    'qualifying_surviving_spouse'])
def test_unrepresented_filing_status_is_refused(filing):
    from dataclasses import replace
    with pytest.raises(tax.TaxEngineUnavailable, match='filing status'):
        tax.engine_year(replace(model().profile, filing_status=filing), fx_cad_per_usd=1)


@pytest.mark.parametrize('inputs', [dict(fx_cad_per_usd=0), dict(fx_cad_per_usd=D('NaN')),
                                   dict(us_carry=(-1, 0)), dict(ca_bank=-1),
                                   dict(us_dividends=1, us_qualified=2)])
def test_invalid_trial_inputs_are_refused_instead_of_clamped(inputs):
    with pytest.raises(tax.TaxEngineUnavailable, match='Invalid FX'):
        tax.engine_year(model().profile, **{'fx_cad_per_usd': 1, **inputs})
