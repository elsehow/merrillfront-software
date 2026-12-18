"""Transport the broker's tax requests to Merrillfront's native engine.

Annual assessments and exit scenarios use the proved engine. The arithmetic
bridge supplies exact calendar screens and evaluates the optimizer's
piecewise-linear search model independently of annual assessment.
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


def evaluate_bridge(operation, inputs=None, **parameters):
    """Evaluate the native arithmetic bridge and return Decimal outputs."""
    values, _ = _bridge_result(operation, inputs or {}, {}, parameters)
    return dict(values)


def bridge_slopes(operation, inputs, outputs, **parameters):
    """Return right slopes, with `outputs` mapping each input to its output."""
    _, slopes = _bridge_result(operation, inputs, outputs, parameters)
    return dict(slopes)


def _bridge_result(operation, inputs, outputs, parameters):
    binary = binary_path()
    try:
        stat = binary.stat()
    except OSError as error:
        raise TaxEngineUnavailable('Build Merrillfront’s finplan-tax binary before planning trades.') from error
    request = {
        'operation': 'evaluate_bridge',
        'graph': {'operation': operation, **parameters},
        'inputs': inputs,
        'right_slopes': outputs,
    }
    payload = json.dumps(_wire(request), sort_keys=True, allow_nan=False)
    return _evaluate_bridge(str(binary), stat.st_mtime_ns, stat.st_size, payload, tuple(sorted(outputs)))


@lru_cache(maxsize=256)
def _evaluate_bridge(binary, mtime, size, payload, requested_slopes):
    def numbers(raw):
        if not isinstance(raw, dict):
            raise ValueError('Invalid native arithmetic outputs')
        values = {}
        for key, value in raw.items():
            if not key or not isinstance(value, str):
                raise ValueError('Invalid native arithmetic output')
            decimal = Decimal(value)
            if not decimal.is_finite():
                raise ValueError('Non-finite native arithmetic result')
            values[key] = decimal
        return values

    try:
        result = subprocess.run([binary], input=payload, text=True, capture_output=True,
                                timeout=15, check=True)
        response = json.loads(result.stdout)
        if (response['schema_version'] != 1 or response['engine'] != 'merrillfront-tax'
                or response['scope'] != 'evaluate_bridge'):
            raise ValueError('Unsupported Merrillfront arithmetic protocol')
        data = response['result']
        values = numbers(data['values'])
        slopes = numbers(data['right_slopes'])
        if not values or set(slopes) != set(requested_slopes):
            raise ValueError('Incomplete native arithmetic result')
    except (OSError, subprocess.SubprocessError, ValueError, KeyError, TypeError, ArithmeticError) as error:
        raise TaxEngineUnavailable('Merrillfront tax evaluation is unavailable or incompatible; rebuild finplan-tax.') from error
    return values, slopes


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


def parameters(filing='married_filing_jointly', year=2026):
    names = {'married_filing_jointly': 'MarriedJoint', 'married_filing_separately': 'MarriedSeparate',
             'single': 'Single', 'head_of_household': 'HeadOfHousehold', 'qualifying_surviving_spouse': 'QualifyingSurvivingSpouse'}
    return evaluate_bridge('parameters', filing=names[filing], year=year)


def bracket_tax(income, brackets):
    return evaluate_bridge('brackets', {'income': income}, brackets=brackets)['tax']


def bracket_rate(income, brackets):
    return bridge_slopes('brackets', {'income': income}, {'income': 'tax'}, brackets=brackets)['income']


def canadian_opening_basis(lots):
    """Pool and estimated CAD cost of each imported position, in the order given.

    Each lot states its symbol, shares, opening USD value and CAD cost per USD
    of that value as low, value and high. The native Canadian cost pool groups
    identical property and returns each lot's (pool, low, value, high).
    """
    lots = list(lots)
    result = _canadian('canadian_opening_basis', {'lots': lots})
    try:
        rows = json.loads(result)['lots']
        if len(rows) != len(lots):
            raise ValueError('Incomplete Canadian opening basis')
        result = []
        for row in rows:
            costs = tuple(Decimal(row['cost'][key]) for key in ('low', 'value', 'high'))
            if not all(cost.is_finite() and cost >= 0 for cost in costs) or not row['pool']:
                raise ValueError('Invalid Canadian opening basis')
            result.append((row['pool'], *costs))
        return tuple(result)
    except (ValueError, KeyError, TypeError, ArithmeticError) as error:
        raise TaxEngineUnavailable(_CANADIAN_COST_UNAVAILABLE) from error


def canadian_pools(symbols):
    """The Canadian cost pool of each symbol, by the rule the native pool uses."""
    symbols = sorted(set(symbols))
    if not symbols:
        return {}
    pools = json.loads(_canadian('canadian_pools', {'symbols': symbols})).get('pools')
    if (not isinstance(pools, dict) or set(pools) != set(symbols)
            or not all(isinstance(pool, str) and pool for pool in pools.values())):
        raise TaxEngineUnavailable(_CANADIAN_COST_UNAVAILABLE)
    return pools


_CANADIAN_COST_UNAVAILABLE = 'Merrillfront Canadian cost evaluation is unavailable or incompatible; rebuild finplan-tax.'


def _canadian(operation, request):
    binary = binary_path()
    try:
        stat = binary.stat()
    except OSError as error:
        raise TaxEngineUnavailable('Build Merrillfront’s finplan-tax binary before planning trades.') from error
    payload = json.dumps(_wire({'operation': operation, **request}), sort_keys=True, allow_nan=False)
    return _canadian_result(str(binary), stat.st_mtime_ns, stat.st_size, operation, payload)


@lru_cache(maxsize=8)
def _canadian_result(binary, mtime, size, operation, payload):
    try:
        result = subprocess.run([binary], input=payload, text=True, capture_output=True,
                                timeout=15, check=True)
        response = json.loads(result.stdout)
        if (response['schema_version'] != 1 or response['engine'] != 'merrillfront-tax'
                or response['scope'] != operation or not isinstance(response['result'], dict)):
            raise ValueError('Unsupported Merrillfront Canadian cost protocol')
        return json.dumps(response['result'])
    except (OSError, subprocess.SubprocessError, ValueError, KeyError, TypeError) as error:
        raise TaxEngineUnavailable(_CANADIAN_COST_UNAVAILABLE) from error


def canadian_bank(gain, bank, year=2026):
    return evaluate_bridge('canadian_bank', {'gain': gain, 'bank': bank},
                           inclusion=parameters(year=year)['inclusion'])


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
