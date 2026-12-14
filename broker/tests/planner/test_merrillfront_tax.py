"""Protocol safety, Rust → arithmetic VM → MILP agreement for the search
graph, and reported figures from the proved engine.

Legal examples live in Merrillfront's Rust and Lean; these tests verify the
language boundary, not a second implementation of the tax rules.
"""
from copy import deepcopy
from decimal import Decimal as D

import cvxpy as cp
import pytest

from src.planner import merrillfront_tax as tax
from src.planner.optimizer.joint_tax import Hinges
from tests.planner.test_joint_tax_model import model


@pytest.mark.parametrize('st,lt,ca', [
    (0,0,0), (-10000,10000,-20000), (10000,-10000,200000),
    (-500000,-100000,-500000), (100000,0,1000000), (0,613700,150000),
])
def test_native_decimal_vm_and_solver_match_even_when_maximizing_tax(st, lt, ca):
    m = model()
    expected = {k: float(v) for k, v in tax.evaluate(tax.annual_program(m.profile),
                {k: D(str(v)) for k, v in m.inputs(st, lt, ca).items()}).items()}
    numeric = m.accounts(st, lt, ca, Hinges())
    for key in expected:
        assert numeric[key] == pytest.approx(expected[key], abs=1e-7)
    a,b,c = cp.Variable(), cp.Variable(), cp.Variable()
    h = Hinges(1e8)
    symbolic = m.accounts(a,b,c,h)
    # Maximization catches positive-part epigraph relaxations that only
    # happen to work when minimizing a tax bill.
    prob = cp.Problem(cp.Maximize(symbolic['us_tax']+symbolic['ca_tax_cad']+symbolic['ca_bank']),
                      h.constraints+[a==st,b==lt,c==ca])
    prob.solve(solver=cp.SCIP)
    assert prob.status == 'optimal'
    for key in ('us_tax', 'ca_tax_cad', 'ca_bank', 'carryforward_st', 'carryforward_lt'):
        result = symbolic[key]
        assert (result.value if isinstance(result,cp.Expression) else result) == pytest.approx(expected[key], abs=.01)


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
        tax.compile_tax('netting')


@pytest.mark.parametrize('mutation', [
    lambda p: p.update(version=99),
    lambda p: p.update(outputs=[]),
    lambda p: p['nodes'].append({'op':'constant','value':'NaN'}),
    lambda p: p['nodes'].append({'op':'input','name':''}),
    lambda p: p['nodes'].append({'op':'execute','value':'anything'}),
    lambda p: p['nodes'].append({'op':'add','a':999999,'b':0}),
    lambda p: p['nodes'].append({'op':'divide','a':0,'value':'0'}),
    lambda p: p['outputs'].update(tax=-1),
])
def test_invalid_graph_fails_closed(mutation):
    graph = deepcopy(tax.compile_tax('netting'))
    mutation(graph)
    with pytest.raises((ValueError,KeyError)):
        tax._validate(graph)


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


def test_rebuilt_binary_invalidates_compiled_graph_cache(monkeypatch, tmp_path):
    import json
    from types import SimpleNamespace
    graph = deepcopy(tax.compile_tax('netting'))
    response = json.dumps({'schema_version': 1, 'engine': 'merrillfront-tax',
                          'scope': 'separate_jurisdictions_before_credits', 'program': graph})
    binary = tmp_path/'engine'
    binary.write_text('revision one')
    monkeypatch.setenv('MERRILLFRONT_TAX_BIN', str(binary))
    calls = []
    def run(*args, **kwargs):
        calls.append(args)
        return SimpleNamespace(stdout=response)
    monkeypatch.setattr(tax.subprocess, 'run', run)
    tax.compile_tax('netting')
    tax.compile_tax('netting')
    first = tax.engine_revision()
    assert len(calls) == 1
    binary.write_text('revision two is a new build')
    tax.compile_tax('netting')
    assert len(calls) == 2
    assert first != tax.engine_revision()


def test_report_assessments_never_read_the_search_graph(monkeypatch):
    from src.planner.tax import estimate_annual_tax, estimate_canadian_tax
    from tests.planner.test_tax import TestEstimateAnnualTax
    def no_graph(*args, **kwargs):
        raise AssertionError('A reported tax figure read the search graph')
    monkeypatch.setattr(tax, 'compile_tax', no_graph)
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
    import json
    from types import SimpleNamespace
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
    import json
    from types import SimpleNamespace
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


@pytest.mark.parametrize('salary,change', [(3500, '0'), (50000, '93'), (85000, '142.20')])
def test_requested_year_reaches_the_canadian_payroll_schedule(salary, change):
    # Hold the income and dollar thresholds fixed. CPP Schedule 1 cuts the
    # employee base rate by 0.2 percentage points in 2027, up to the ceiling.
    income = [['EmploymentSalary', D(salary)]]
    person = dict(born='1980-01-01', us=income, canada=income)

    def contributions(year):
        assessment, _ = tax.assess_year(dict(operation='year', year=year, usd_per_cad=D(1),
                                             joint=False, people=[person]))
        return assessment['canada'][0]['contributions']

    assert contributions(2026) - contributions(2027) == D(change)
