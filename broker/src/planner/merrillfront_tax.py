"""Adapter to Merrillfront's one tax engine; it contains no tax rules.

Every tax figure this planner reports, stores or acts on is a dry run of the
year by the proved engine (``assess_year``: ``finplan-tax``'s ``year``
operation, ``tax::engine::trial``), given what each country reads of the
year with a candidate's trades. Rust also supplies a piecewise-linear
expression graph of the same year (``compile_tax``): an approximation the
optimizer searches over, because a mixed-integer program needs its kinks,
and never a figure a plan reports. ``tax::bridge`` documents where it
departs from the engine. The portfolio's annual estimate and exit
scenario taxes also read the proved engine; the existing expatriation
exclusion allocator supplies scenario inputs only. Missing/stale protocol support is an error, never a Python
fallback.
"""
from decimal import Decimal
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import subprocess
from . import clock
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


def engine_year(profile, *, year=None, fx_cad_per_usd, us_st=0, us_lt=0, us_dividends=0,
                us_qualified=0, ca_gain=0, ca_distributions_cad=0, us_carry=(0, 0), ca_bank=0):
    """The proved engine's request for a year of ``profile``'s household: its
    owner and, on a joint return, their spouse, each born on January 1 of
    their ``birth_year`` with their declared ordinary incomes; the owner's
    account's distributions and gains as each country reads them (the US in
    US dollars, Canada in Canadian); the US capital losses carried in, short
    and long; and the owner's Canadian net capital loss carried in."""
    if profile.filing_status not in ('single', 'married_filing_jointly'):
        raise TaxEngineUnavailable('The tax engine adapter supports single or joint US returns only; '
                                   'this filing status cannot be assessed.')
    members = profile.members
    if not members:
        raise TaxEngineUnavailable('The tax profile names no member and date of birth; '
                                   'the tax engine reads each person\'s age.')
    joint = profile.filing_status == 'married_filing_jointly'
    if joint and len(members) < 2:
        raise TaxEngineUnavailable('A joint return needs the spouse\'s date of birth.')
    expected_members = 2 if joint else 1
    if len(members) != expected_members:
        raise TaxEngineUnavailable('The tax profile must name exactly the people on this US return.')
    fx = Decimal(str(fx_cad_per_usd))
    carried = tuple(Decimal(str(v)) for v in us_carry)
    dividends, qualified, bank = map(lambda v: Decimal(str(v)),
                                      (us_dividends, us_qualified, ca_bank))
    distributions = Decimal(str(ca_distributions_cad))
    if (not fx.is_finite() or fx <= 0 or len(carried) != 2
            or any(not v.is_finite() or v < 0 for v in (*carried, dividends, qualified, bank, distributions))
            or qualified > dividends):
        raise TaxEngineUnavailable('Invalid FX, loss carryforward or distributions for the tax engine.')
    zero = Decimal(0)
    people = []
    for index, member in enumerate(members[:2 if joint else 1]):
        us = [[facet, usd] for facet, usd, _ in member.incomes]
        canada = [[facet, cad] for facet, _, cad in member.incomes]
        if index == 0:
            qualified = Decimal(str(us_qualified))
            us += [['OrdinaryDividendUS', Decimal(str(us_dividends)) - qualified],
                   ['QualifiedDividendUS', qualified],
                   ['RealizedSTCGUS', Decimal(str(us_st))], ['RealizedLTCGUS', Decimal(str(us_lt))]]
            canada += [['OrdinaryDividendUS', Decimal(str(ca_distributions_cad))],
                       ['RealizedGainCA', Decimal(str(ca_gain))]]
        people.append({'born': f'{member.birth_year:04d}-01-01',
                       'us': [e for e in us if Decimal(str(e[1])) != zero],
                       'canada': [e for e in canada if Decimal(str(e[1])) != zero],
                       'canada_losses': Decimal(str(ca_bank)) if index == 0 else zero})
    return {'operation': 'year', 'year': clock.today().year if year is None else int(year),
            'usd_per_cad': Decimal(1) / fx, 'joint': joint, 'people': people,
            'us_losses': [Decimal(str(us_carry[0])), Decimal(str(us_carry[1]))]}


def assess_year(request):
    """The proved engine's dry run of a year (``engine_year``): every figure
    as a Decimal, each Canadian return's in a list, and an audit receipt.
    ``expatriation_year`` also returns its explicit scenario allocation."""
    revision = engine_revision()
    payload = json.dumps(_wire(request), sort_keys=True, allow_nan=False)
    result = _assess_year(str(binary_path()), revision, payload)
    if engine_revision() != revision:
        raise TaxEngineUnavailable('Merrillfront tax engine changed during assessment; retry planning.')
    audit = {'engine': 'merrillfront-tax', 'schema_version': 1, 'scope': 'proved_engine_year',
             'binary_sha256': revision, 'input_sha256': hashlib.sha256(payload.encode()).hexdigest()}
    return result, audit


@lru_cache(maxsize=1024)
def _assess_year(binary, revision, payload):
    def number(value):
        out = Decimal(value)
        if not out.is_finite():
            raise ValueError('Non-finite tax result')
        return out
    try:
        raw = subprocess.run([binary], input=payload, text=True, capture_output=True,
                             check=True, timeout=15)
        response = json.loads(raw.stdout)
        if (response['schema_version'] != 1 or response['engine'] != 'merrillfront-tax'
                or response['scope'] != 'proved_engine_year'):
            raise ValueError('Unsupported tax engine')
        r = response['result']
        required = {'us_before_credits', 'us', 'us_regular', 'us_credit', 'us_minimum',
                    'us_niit', 'us_additional', 'us_agi', 'us_ordinary_tax', 'us_lt_tax',
                    'us_ordinary_income', 'us_lt_income', 'us_nii', 'us_taxable_st', 'us_taxable_lt',
                    'us_ordinary_rate', 'us_lt_rate', 'us_losses', 'canada', 'tax'}
        ca_required = {'before_credits', 'tax', 'contributions', 'losses', 'regular_tax',
                       'federal_tax', 'bc_tax', 'minimum_tax', 'taxable_income', 'taxable_gain',
                       'loss_applied', 'marginal_rate'}
        request = json.loads(payload)
        expatriation = request['operation'] == 'expatriation_year'
        year = request['trial'] if expatriation else request
        if (not isinstance(r, dict) or set(r) != required
                or not isinstance(r['us_losses'], list) or len(r['us_losses']) != 2
                or not isinstance(r['canada'], list)
                or len(r['canada']) != len(year['people'])
                or any(not isinstance(c, dict) or set(c) != ca_required for c in r['canada'])):
            raise ValueError('Incomplete proved tax assessment')
        out = {k: number(v) for k, v in r.items() if k not in ('canada', 'us_losses')}
        out['us_losses'] = tuple(number(v) for v in r['us_losses'])
        out['canada'] = tuple({k: number(v) for k, v in c.items()} for c in r['canada'])
        if expatriation:
            allocation = response['expatriation']
            if not isinstance(allocation, dict) or set(allocation) != {'exclusion', 'st', 'lt'}:
                raise ValueError('Incomplete expatriation allocation')
            out['expatriation'] = {k: number(v) for k, v in allocation.items()}
    except (OSError, subprocess.SubprocessError, ValueError, KeyError, TypeError, ArithmeticError) as error:
        raise TaxEngineUnavailable('Merrillfront tax assessment failed; no plan can be certified.') from error
    return out
