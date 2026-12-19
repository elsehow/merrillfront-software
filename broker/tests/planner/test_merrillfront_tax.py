"""Native arithmetic transport and tax-year requests for the broker."""
import json
from decimal import Decimal as D
from types import SimpleNamespace

import pytest

from src.planner import merrillfront_tax as tax

from tests.planner.test_joint_tax_model import model


def taxable_gain(gain, inclusion=D('0.5')):
    return tax.evaluate_bridge('canadian_bank', {'gain': gain, 'bank': 0}, inclusion=inclusion)['taxable']


def test_native_taxable_gain_applies_the_inclusion_rate():
    assert taxable_gain(10_000) == D('5000')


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
        tax.evaluate_bridge('parameters', filing='Single', year=2026)


def _bridge_response(values, slopes):
    return {'schema_version': 1, 'engine': 'merrillfront-tax', 'scope': 'evaluate_bridge',
            'result': {'values': values, 'right_slopes': slopes}}


@pytest.mark.parametrize('response', [
    _bridge_response({'taxable': 'NaN'}, {}),
    _bridge_response({'taxable': 123}, {}),
    _bridge_response({}, {}),
    _bridge_response({'taxable': '123'}, {'income': 'Infinity'}),
    _bridge_response({'taxable': '123'}, {'unrequested': '0.1'}),
    {'schema_version': 1, 'engine': 'merrillfront-tax',
     'scope': 'separate_jurisdictions_before_credits', 'program': {}},
])
def test_invalid_or_stale_response_is_refused(response, monkeypatch, tmp_path):
    binary = tmp_path / 'engine'
    binary.touch()
    monkeypatch.setenv('MERRILLFRONT_TAX_BIN', str(binary))
    monkeypatch.setattr(tax.subprocess, 'run',
                        lambda *args, **kwargs: SimpleNamespace(stdout=json.dumps(response)))
    with pytest.raises(tax.TaxEngineUnavailable, match='incompatible'):
        taxable_gain(1230)


def test_decimal_zero_with_large_scale_has_valid_wire_representation():
    assert tax._wire(D('0E-29')) == '0'
    assert tax._wire(D('1E+6')) == '1000000'
    with pytest.raises(ValueError):
        tax._wire(D('NaN'))


def test_canadian_bank_replays_years_sequentially():
    from src.planner.ca_ledger import bank_before_year
    class Replay:
        yearly = {2024: D(100000), 2025: D(-20000)}
        def net_for_year(self, y): return self.yearly[y]
    # An earlier taxable gain does not erase a later loss carryforward.
    assert bank_before_year(D(1000), Replay(), 2026, 2023) == D(10000)


def test_native_result_cache_tracks_executable_and_request(monkeypatch, tmp_path):
    response = json.dumps(_bridge_response({'taxable': '1'}, {}))
    binary = tmp_path / 'engine'
    binary.write_text('revision one')
    monkeypatch.setenv('MERRILLFRONT_TAX_BIN', str(binary))
    calls = []

    def run(*args, **kwargs):
        calls.append(json.loads(kwargs['input']))
        return SimpleNamespace(stdout=response)

    monkeypatch.setattr(tax.subprocess, 'run', run)
    assert taxable_gain(D(10)) == D(1)
    assert taxable_gain(D(10)) == D(1)
    first = tax.engine_revision()
    assert len(calls) == 1
    assert calls[0]['inputs'] == {'bank': 0, 'gain': '10'}
    assert calls[0]['graph'] == {'operation': 'canadian_bank', 'inclusion': '0.5'}

    taxable_gain(D(20))
    assert len(calls) == 2

    binary.write_text('revision two is a new build')
    taxable_gain(D(10))
    assert len(calls) == 3
    assert first != tax.engine_revision()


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
