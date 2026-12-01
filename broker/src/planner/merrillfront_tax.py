"""Arithmetic-only adapter to Merrillfront's single tax implementation.

Rust supplies the expression graph. This module evaluates its arithmetic or
translates it into cvxpy via the optimizer's positive-part adapter; it contains
no tax rules. Missing/stale protocol support is an error, never a Python fallback.
"""
from decimal import Decimal
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import subprocess
from .runtime import location


class TaxEngineUnavailable(ValueError):
    pass


def binary_path():
    if os.environ.get('MERRILLFRONT_TAX_BIN'):
        return location('MERRILLFRONT_TAX_BIN')
    return location('MERRILLFRONT_BIN_DIR') / 'finplan-tax'


def _wire(value):
    if isinstance(value, Decimal):
        if not value.is_finite():
            raise ValueError('Non-finite tax input')
        return format(value, "f") if value else "0"
    if isinstance(value, float):
        return _wire(Decimal(str(value)))
    if isinstance(value, dict):
        return {k: _wire(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [_wire(v) for v in value]
    return value


def compile_tax(operation, **parameters):
    binary = binary_path()
    try:
        stat = binary.stat()
    except OSError as error:
        raise TaxEngineUnavailable('Build Merrillfront’s finplan-tax binary before planning trades.') from error
    request = json.dumps(_wire({'operation': operation, **parameters}), sort_keys=True, allow_nan=False)
    return _compile(str(binary), stat.st_mtime_ns, stat.st_size, request)


@lru_cache(maxsize=256)
def _compile(binary, mtime, size, request):
    try:
        result = subprocess.run([binary], input=request, text=True, capture_output=True,
                                timeout=15, check=True)
        response = json.loads(result.stdout)
        if response['schema_version'] != 1 or response['engine'] != 'merrillfront-tax' or response['scope'] != 'separate_jurisdictions_before_credits':
            raise ValueError('Unsupported Merrillfront tax protocol')
        program = response['program']
        _validate(program)
    except (OSError, subprocess.SubprocessError, ValueError, KeyError, TypeError, ArithmeticError) as error:
        raise TaxEngineUnavailable('Merrillfront tax evaluation is unavailable or incompatible; rebuild finplan-tax.') from error
    return program


def _validate(program):
    if not isinstance(program, dict) or set(program) != {'version', 'nodes', 'outputs'}:
        raise ValueError('Invalid tax program')
    if type(program['version']) is not int or program['version'] != 1 or not isinstance(program['nodes'], list) or not 0 < len(program['nodes']) <= 20000:
        raise ValueError('Unsupported tax arithmetic')
    refs = {'add': ('a', 'b'), 'sub': ('a', 'b'), 'scale': ('a',), 'divide': ('a',), 'positive': ('a',), 'constant': (), 'input': ()}
    for i, node in enumerate(program['nodes']):
        if not isinstance(node, dict) or node.get('op') not in refs:
            raise ValueError('Unknown tax arithmetic')
        op = node['op']
        fields = {'op', *refs[op]}
        fields.update({'value'} if op in ('constant', 'scale', 'divide') else {'name'} if op == 'input' else set())
        if set(node) != fields:
            raise ValueError('Invalid tax node fields')
        for key in refs[op]:
            if type(node[key]) is not int or not 0 <= node[key] < i:
                raise ValueError('Invalid tax graph reference')
        if op == 'input' and (not isinstance(node['name'], str) or not node['name']):
            raise ValueError('Invalid tax input name')
        if op in ('constant', 'scale', 'divide'):
            try:
                coefficient = Decimal(str(node['value']))
            except ArithmeticError as error:
                raise ValueError('Invalid tax coefficient') from error
            if not coefficient.is_finite() or (op == 'divide' and coefficient == 0):
                raise ValueError('Invalid tax coefficient or divisor')
    outputs = program['outputs']
    if not isinstance(outputs, dict) or not outputs or any(not isinstance(k,str) or not k or type(i) is not int or not 0 <= i < len(program['nodes']) for k,i in outputs.items()):
        raise ValueError('Invalid tax output')


def evaluate(program, inputs, *, positive=None, number=Decimal):
    positive = positive or (lambda value: max(number(0), value))
    values = []
    for node in program['nodes']:
        op = node['op']
        if op == 'constant':
            value = number(str(node['value']))
        elif op == 'input':
            value = inputs[node['name']]
        elif op == 'add':
            value = values[node['a']] + values[node['b']]
        elif op == 'sub':
            value = values[node['a']] - values[node['b']]
        elif op == 'scale':
            value = values[node['a']] * number(str(node['value']))
        elif op == 'divide':
            value = values[node['a']] / number(str(node['value']))
        elif op == 'positive':
            value = positive(values[node['a']])
        else:
            raise ValueError('Unknown tax arithmetic')
        values.append(value)
    return {name: values[i] for name, i in program['outputs'].items()}


def slope(program, inputs, variable, output):
    """Right directional derivative of the supplied arithmetic, including kinks."""
    values, slopes = [], []
    for n in program['nodes']:
        op = n['op']
        if op == 'constant': v, d = Decimal(str(n['value'])), Decimal(0)
        elif op == 'input': v, d = inputs[n['name']], Decimal(n['name'] == variable)
        elif op == 'add': v, d = values[n['a']]+values[n['b']], slopes[n['a']]+slopes[n['b']]
        elif op == 'sub': v, d = values[n['a']]-values[n['b']], slopes[n['a']]-slopes[n['b']]
        elif op == 'scale': v, d = values[n['a']]*Decimal(str(n['value'])), slopes[n['a']]*Decimal(str(n['value']))
        elif op == 'divide': v, d = values[n['a']]/Decimal(str(n['value'])), slopes[n['a']]/Decimal(str(n['value']))
        elif op == 'positive':
            a = values[n['a']]
            v = max(Decimal(0), a)
            d = slopes[n['a']] if a > 0 else (max(Decimal(0), slopes[n['a']]) if a == 0 else Decimal(0))
        else: raise ValueError('Unknown tax arithmetic')
        values.append(v); slopes.append(d)
    return slopes[program['outputs'][output]]


def policies(profile):
    """Adapt the existing declarative profile; no formulas are defined here."""
    statutory = parameters(profile.filing_status, profile.brackets_year or 2026)
    pairs = lambda rows: [(b.floor, b.rate) for b in rows]
    return {
        'us': {'ordinary': pairs(profile.ordinary_brackets), 'long_term': pairs(profile.lt_cap_gains_brackets),
               'deduction': profile.standard_deduction, 'loss_cap': statutory['loss_cap'],
               'niit_threshold': profile.niit_threshold, 'niit_rate': profile.niit_rate if profile.niit_threshold > 0 else 0},
        'ca': {'federal': pairs(profile.canada_federal_brackets), 'bc': pairs(profile.canada_bc_brackets),
               'inclusion': statutory['inclusion'], 'bpa_max': profile.canada_basic_personal,
               'bpa_min': profile.canada_basic_personal_min if profile.canada_basic_personal_min is not None else profile.canada_basic_personal,
               'bpa_start': profile.canada_bpa_phaseout_start or 0, 'bpa_end': profile.canada_bpa_phaseout_end or 0,
               'bc_bpa': profile.canada_bc_basic_personal},
    }


def annual_program(profile):
    return compile_tax('annual', **policies(profile))


def receipt(program):
    return {'engine': 'merrillfront-tax', 'schema_version': 1,
            'binary_sha256': engine_revision(), 'program_sha256': hashlib.sha256(json.dumps(program, sort_keys=True).encode()).hexdigest(),
            'scope': 'separate_jurisdictions_before_credits'}


def parameters(filing='married_filing_jointly', year=2026):
    names = {'married_filing_jointly': 'MarriedJoint', 'married_filing_separately': 'MarriedSeparate',
             'single': 'Single', 'head_of_household': 'HeadOfHousehold', 'qualifying_surviving_spouse': 'QualifyingSurvivingSpouse'}
    return evaluate(compile_tax('parameters', filing=names[filing], year=year), {})


def bracket_tax(income, brackets):
    return evaluate(compile_tax('brackets', brackets=brackets), {'income': Decimal(str(income))})['tax']


def bracket_rate(income, brackets):
    return slope(compile_tax('brackets', brackets=brackets), {'income': Decimal(str(income))}, 'income', 'tax')


def canadian_bank(gain, bank, year=2026):
    return evaluate(compile_tax('canadian_bank', inclusion=parameters(year=year)['inclusion']),
                    {'gain': Decimal(str(gain)), 'bank': Decimal(str(bank))})


def engine_revision():
    binary = binary_path()
    try:
        stat = binary.stat()
        return _binary_digest(str(binary), stat.st_mtime_ns, stat.st_size)
    except OSError as error:
        raise TaxEngineUnavailable('Build Merrillfront’s finplan-tax binary before planning trades.') from error


@lru_cache(maxsize=4)
def _binary_digest(path, mtime, size):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def assess_tax(operation, inputs, **parameters):
    """Direct Rust Decimal assessment, used to verify emitted sale quantities."""
    revision = engine_revision()
    payload = _wire({'operation': operation, **parameters, 'inputs': inputs})
    try:
        raw = subprocess.run([str(binary_path())], input=json.dumps(payload), text=True,
                             capture_output=True, check=True, timeout=15)
        response = json.loads(raw.stdout)
        if response['schema_version'] != 1 or response['engine'] != 'merrillfront-tax' or response['scope'] != 'separate_jurisdictions_before_credits':
            raise ValueError('Unsupported tax engine')
        _validate(response['program'])
        values = {key: Decimal(value) for key, value in response['result'].items()}
        if set(values) != set(response['program']['outputs']) or not all(value.is_finite() for value in values.values()):
            raise ValueError('Non-finite tax result')
    except (OSError, subprocess.SubprocessError, ValueError, KeyError, TypeError, ArithmeticError) as error:
        raise TaxEngineUnavailable('Merrillfront tax assessment failed; no plan can be certified.') from error
    if engine_revision() != revision:
        raise TaxEngineUnavailable('Merrillfront tax engine changed during assessment; retry planning.')
    audit = receipt(response['program'])
    audit['input_sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True).encode()).hexdigest()
    return values, audit
