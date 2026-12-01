"""Protocol safety and Rust → arithmetic VM → MILP agreement.

Legal examples live in Merrillfront/shared_income.rs; these tests verify the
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
    expected, receipt = m.assess(st, lt, ca)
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
    for key in expected:
        result = symbolic[key]
        assert (result.value if isinstance(result,cp.Expression) else result) == pytest.approx(expected[key], abs=.01)
    assert receipt['scope'] == 'separate_jurisdictions_before_credits'
    assert len(receipt['binary_sha256']) == len(receipt['input_sha256']) == 64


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


def test_receipt_changes_with_inputs_but_rules_stay_identical():
    m = model()
    _, a = m.assess(0,0,0)
    _, b = m.assess(0,1,0)
    assert a['program_sha256'] == b['program_sha256']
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
