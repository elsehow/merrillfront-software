"""Native arithmetic transport and proved assessment receipts for the broker."""
import json
from decimal import Decimal as D
from types import SimpleNamespace

import pytest

from src.planner import merrillfront_tax as tax

from tests.planner.test_joint_tax_model import model


def test_native_bracket_slope_at_a_threshold():
    brackets = [(0, D('0.1')), (10_000, D('0.2'))]
    assert tax.bracket_tax(10_000, brackets) == D('1000')
    assert tax.bracket_rate(10_000, brackets) == D('0.2')


@pytest.mark.parametrize('st,lt,ca', [(0,0,0), (-10000,10000,-20000), (0,613700,150000)])
def test_reported_figures_are_the_proved_engines_year(st, lt, ca):
    m = model()
    reported, receipt = m.assess(st, lt, ca)
    year, _ = tax.assess_year(m.year(st, lt, ca))
    assert reported['us_tax'] == float(year['us_before_credits'])
    assert reported['ca_tax_cad'] == float(year['canada'][0]['before_credits'])
    assert reported['household_tax'] == float(year['tax'])
    assert (reported['carryforward_st'], reported['carryforward_lt']) == tuple(map(float, year['us_losses']))
    assert receipt['scope'] == 'proved_engine_year'
    assert len(receipt['binary_sha256']) == len(receipt['input_sha256']) == 64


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
        replace(m, profile=replace(m.profile, members=())).assess(0, 0, 0)
    with pytest.raises(tax.TaxEngineUnavailable, match='spouse'):
        replace(m, profile=replace(m.profile, members=m.profile.members[:1])).assess(0, 0, 0)


def test_missing_engine_never_falls_back(monkeypatch, tmp_path):
    monkeypatch.setenv('MERRILLFRONT_TAX_BIN', str(tmp_path/'absent'))
    with pytest.raises(tax.TaxEngineUnavailable, match='Build Merrillfront'):
        tax.evaluate_bridge('parameters', filing='Single', year=2026)


def _bridge_response(values, slopes):
    return {'schema_version': 1, 'engine': 'merrillfront-tax', 'scope': 'evaluate_bridge',
            'result': {'values': values, 'right_slopes': slopes}}


@pytest.mark.parametrize('response', [
    _bridge_response({'tax': 'NaN'}, {'income': '0.1'}),
    _bridge_response({'tax': 123}, {'income': '0.1'}),
    _bridge_response({}, {'income': '0.1'}),
    _bridge_response({'tax': '123'}, {'income': 'Infinity'}),
    _bridge_response({'tax': '123'}, {}),
    _bridge_response({'tax': '123'}, {'unrequested': '0.1'}),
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
        tax.bracket_rate(1230, [(0, D('0.1'))])


def test_decimal_zero_with_large_scale_has_valid_wire_representation():
    assert tax._wire(D('0E-29')) == '0'
    assert tax._wire(D('1E+6')) == '1000000'
    with pytest.raises(ValueError):
        tax._wire(D('NaN'))


def test_receipt_changes_with_inputs_but_the_engine_stays_identical():
    m = model()
    _, a = m.assess(0,0,0)
    _, b = m.assess(0,1,0)
    assert a['binary_sha256'] == b['binary_sha256']
    assert a['input_sha256'] != b['input_sha256']


def test_canadian_bank_replays_years_sequentially():
    from src.planner.ca_ledger import bank_before_year
    class Replay:
        yearly = {2024: D(100000), 2025: D(-20000)}
        def net_for_year(self, y): return self.yearly[y]
    # An earlier taxable gain does not erase a later loss carryforward.
    assert bank_before_year(D(1000), Replay(), 2026, 2023) == D(10000)


def test_native_result_cache_tracks_executable_and_request(monkeypatch, tmp_path):
    response = json.dumps(_bridge_response({'tax': '1'}, {}))
    binary = tmp_path / 'engine'
    binary.write_text('revision one')
    monkeypatch.setenv('MERRILLFRONT_TAX_BIN', str(binary))
    calls = []

    def run(*args, **kwargs):
        calls.append(json.loads(kwargs['input']))
        return SimpleNamespace(stdout=response)

    monkeypatch.setattr(tax.subprocess, 'run', run)
    brackets = [(0, D('0.1'))]
    assert tax.bracket_tax(D(10), brackets) == D(1)
    assert tax.bracket_tax(D(10), brackets) == D(1)
    first = tax.engine_revision()
    assert len(calls) == 1
    assert calls[0]['inputs'] == {'income': '10'}
    assert calls[0]['graph'] == {'operation': 'brackets', 'brackets': [[0, '0.1']]}

    tax.bracket_tax(D(20), brackets)
    assert len(calls) == 2

    binary.write_text('revision two is a new build')
    tax.bracket_tax(D(10), brackets)
    assert len(calls) == 3
    assert first != tax.engine_revision()


def test_report_assessments_never_read_the_search_graph(monkeypatch):
    from src.planner.tax import estimate_annual_tax, estimate_canadian_tax
    from tests.planner.test_tax import TestEstimateAnnualTax
    def no_graph(*args, **kwargs):
        raise AssertionError('A reported tax figure read the search graph')
    monkeypatch.setattr(tax, 'evaluate_bridge', no_graph)
    p = TestEstimateAnnualTax()._profile()
    r = estimate_annual_tax(p, D(10000), D(20000), D(5000), D(0),
                            ca_net_gains_cad=D(30000), fx_usd_cad=D(1))
    c = estimate_canadian_tax(p, D(30000), D(5000), D(0), fx_usd_cad=D(1))
    # The annual return also reports the US dividend. Its US tax creates
    # a Canadian s. 20(11) deduction that the Canada-only inputs lack.
    assert r['ca_tax'] == D('75988.43')
    assert c['total_tax'] == D('76025.36')
    canada_only = estimate_annual_tax(
        p, D(0), D(0), D(0), D(0), ca_net_gains_cad=D(30000),
        canadian_distributions_cad=D(5000), fx_usd_cad=D(1))
    assert canada_only['ca_tax'] == c['total_tax']
    assert r['engine_receipt']['scope'] == c['engine_receipt']['scope'] == 'proved_engine_year'
    assert r['ordinary_income'] == D(277800)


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


def test_stale_year_protocol_without_reporting_parts_is_refused(monkeypatch, tmp_path):
    binary = tmp_path / 'old-engine'
    binary.write_text('invented obsolete executable')
    monkeypatch.setenv('MERRILLFRONT_TAX_BIN', str(binary))
    monkeypatch.setattr(tax.subprocess, 'run', lambda *args, **kwargs: SimpleNamespace(stdout=json.dumps({
        'schema_version': 1, 'engine': 'merrillfront-tax', 'scope': 'proved_engine_year',
        'result': {'us_before_credits': '123', 'us_losses': ['0', '0'], 'canada': [], 'tax': '123'},
    })))
    with pytest.raises(tax.TaxEngineUnavailable, match='assessment failed'):
        tax.assess_year(tax.engine_year(model().profile, fx_cad_per_usd=1))


def test_expatriation_response_requires_its_scenario_allocation(monkeypatch):
    request = tax.engine_year(model().profile, fx_cad_per_usd=1)
    request.pop('operation')
    scenario = {'operation': 'expatriation_year', 'trial': request,
                'disposition': dict(st_gains=4321, lt_gains=0, st_losses=0,
                                    lt_losses=0, exclusion=0)}
    original_run = tax.subprocess.run
    def without_allocation(*args, **kwargs):
        response = json.loads(original_run(*args, **kwargs).stdout)
        response.pop('expatriation')
        return SimpleNamespace(stdout=json.dumps(response))
    monkeypatch.setattr(tax.subprocess, 'run', without_allocation)
    with pytest.raises(tax.TaxEngineUnavailable, match='assessment failed'):
        tax.assess_year(scenario)


@pytest.mark.parametrize('salary,change', [(3500, '-0.35'), (50000, '88'), (85000, '67.40'), (87400, '-28.60')])
def test_requested_year_reaches_the_canadian_payroll_schedule(salary, change):
    # At $85,000, CPP falls from $4,230.45 + $416 to $4,209 + $332.
    # At $87,400, the new CPP2 ceiling adds $96, reversing the saving.
    # EI rises from 1.63% of up to $68,900 to 1.64% of up to $70,800.
    # At both ceilings the increase is $1,161.12 - $1,123.07 = $38.05.
    income = [['EmploymentSalary', D(salary)]]
    person = dict(born='1980-01-01', us=income, canada=income)

    def contributions(year):
        assessment, _ = tax.assess_year(dict(operation='year', year=year, usd_per_cad=D(1),
                                             joint=False, people=[person]))
        return assessment['canada'][0]['contributions']

    assert contributions(2026) - contributions(2027) == D(change)
