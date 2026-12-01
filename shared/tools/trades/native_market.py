"""Transport the native dated-market receipt; no market/tax model lives here.

Rust owns source parsing, date joins, forecasts and account eligibility. These
checks preserve its declaration through jobs, comparisons and cache reads.
"""
from pathlib import Path
import json
import subprocess
import math
from datetime import date
from tools.comparison.native_audit import sha


def digest(value):
    return isinstance(value, str) and len(value) == 64 and all(c in '0123456789abcdef' for c in value)


def fund_proxies(receipt):
    """Preserve native proxy scope and all component dependencies, without returns arithmetic."""
    try:
        deck = receipt['deck']
        kinds = {'reinvested_monthly_proxy_prefix': 'monthly_constant_weight_prefix',
                 'observed_fund_with_treasury_income_prefix': 'treasury_income_prefix'}
        expected = {f['return_column'].removeprefix('FUND_').removesuffix('_RETURN'): kinds[f['history_kind']]
                    for f in deck.get('funds', []) if f['history_kind'] in kinds}
        if 'fund_proxies' not in receipt:
            if expected:
                raise ValueError('missing native proxy declaration')
            return
        proxies = receipt['fund_proxies']
        if not isinstance(proxies, dict) or not proxies or set(proxies) != set(expected):
            raise ValueError('different native proxy inventory')
        def month(value):
            day = date.fromisoformat(value + '-01')
            if day.isoformat()[:7] != value:
                raise ValueError('noncanonical month')
            return 12*day.year + day.month
        for name, item in proxies.items():
            if (item['kind'] != expected[name]
                    or item['calibration_validated'] is not False
                    or name not in receipt['sources']
                    or type(item['proxy_months']) is not int
                    or not 0 <= item['proxy_months'] <= deck['months']
                    or min(deck['months'], max(0, month(item['observed_from']) - month(deck['start']))) != item['proxy_months']):
                raise ValueError('invalid proxy scope')
            if item['kind'] == 'treasury_income_prefix':
                if (set(item) != {'kind','observed_from','proxy_months','source','spec',
                                 'original_term_months','prefix_capital_distributions',
                                 'observed_cash_timing','calibration_validated'}
                        or item['source'] != name+'/prefix/treasury'
                        or item['source'] not in receipt['sources']
                        or item['prefix_capital_distributions'] != 'no_capital_distributions_modeled'
                        or item['observed_cash_timing'] != 'ex_date_reinvestment_not_payment_date_tax_ledger'
                        or not isinstance(item['spec'], dict)
                        or set(item['spec']) != {'min_months','max_months','annual_fee'}):
                    raise ValueError('invalid income proxy declaration')
                continue
            if (set(item) != {'kind','observed_from','proxy_months','component_weights',
                             'additional_costs','calibration_validated'}
                    or item['additional_costs'] != 'not_applied'):
                raise ValueError('invalid reinvested proxy declaration')
            weights = item['component_weights']
            if (not isinstance(weights, dict) or not weights
                    or any(k not in receipt['sources'] or not k.startswith(name+'/prefix/') for k in weights)
                    or any(type(w) not in (float,int) or not math.isfinite(w) or not 0 < w <= 1 for w in weights.values())
                    or abs(sum(weights.values()) - 1) > 1e-12):
                raise ValueError('invalid proxy dependencies')
    except (KeyError, ValueError, TypeError, AttributeError) as error:
        raise ValueError('Native fund proxy declaration is incomplete or inconsistent') from error


def validate(receipt, policies):
    policies = list(policies)
    if receipt is None:
        if any(p.get('dated_market_forecast') is not None for p in policies):
            raise ValueError('Dated policies require their complete native market receipt')
        return None
    if (not isinstance(receipt, dict) or receipt.get('kind') != 'dated_market_inputs_v1'
            or receipt.get('bond_coverage', 'allow_base_fallback') not in ('allow_base_fallback', 'require_named')
            or receipt.get('calibration_validated') is not False
            or receipt.get('recommendation_authority') is not False
            or type(receipt.get('block_size')) is not int or receipt['block_size'] <= 0
            or not isinstance(receipt.get('sources'), dict) or not receipt['sources']
            or not isinstance(receipt.get('accounts'), dict) or not receipt['accounts']):
        raise ValueError('Unsupported native dated market receipt')
    deck = receipt.get('deck', {})
    if (not isinstance(deck, dict) or deck.get('kind') != 'dated_shared_market_deck_v1'
            or not digest(deck.get('observations_sha256'))
            or deck.get('tax_character_validated') is not False
            or not isinstance(deck.get('base'), dict)
            or type(deck.get('months')) is not int or deck['months'] <= 0):
        raise ValueError('Dated market receipt lacks its exact observations')
    for source in [receipt.get('manifest', {}), *receipt['sources'].values()]:
        if (not isinstance(source, dict) or not digest(source.get('sha256'))
                or not isinstance(source.get('path'), str) or not Path(source['path']).is_absolute()):
            raise ValueError('Dated market receipt lacks a source identity')
    proxy = deck.get('equity_proxy')
    if proxy is not None:
        source = receipt['sources'].get('equity_proxy', {})
        if (not isinstance(proxy, dict)
                or set(proxy) != {'label', 'history_kind', 'dividend_assumption'}
                or not isinstance(proxy['label'], str) or not proxy['label'].strip()
                or proxy['label'] != source.get('label')
                or proxy['history_kind'] != 'nominal_usd_reinvested_monthly_total_return'
                or proxy['dividend_assumption'] != 'retain_base_dividend_and_withholding_legs'):
            raise ValueError('Dated equity proxy lacks its source or explicit dividend assumption')
    elif 'equity_proxy' in receipt['sources']:
        raise ValueError('Dated equity source lacks its native proxy declaration')
    fund_proxies(receipt)
    for policy in policies:
        if (not isinstance(policy, dict) or policy.get('market_forecast') is not None
                or policy.get('dated_market_forecast') != dict(base=deck['base'], observations_sha256=deck['observations_sha256'])):
            raise ValueError('Native policy differs from the declared dated market')
    return receipt


def exported(value):
    return validate(value.get('market_inputs'), (p['params'] for p in value['policies']))


def job(value):
    policies = [value['trial']['params']]
    policies.extend(p['params'] for p in value.get('conditional_policies', {}).get('policies', []))
    return validate(value.get('market_inputs'), policies)


def files(receipt):
    """Every raw source participates in revocation, even with an unchanged manifest."""
    if receipt is None:
        return {}
    validate(receipt, [])
    result = {}
    for source in [receipt['manifest'], *receipt['sources'].values()]:
        path = source['path']
        if (str(Path(path).resolve()) != path
                or (path in result and result[path] != source['sha256'])
                or sha(path) != source['sha256']):
            raise ValueError('Dated market source changed since native export')
        result[path] = source['sha256']
    return result


def inspect(binary, manifest):
    """Ask the native loader for dependencies; never parse its financial inputs."""
    binary, manifest = Path(binary).resolve(), Path(manifest).resolve()
    engine_hash, manifest_hash = sha(binary), sha(manifest)
    process = subprocess.run([str(binary), 'market-inputs', '--input', str(manifest)],
                             capture_output=True, text=True, timeout=180)
    if process.returncode:
        raise ValueError('Native market inspection failed: '+process.stderr[-1600:])
    receipt = validate(json.loads(process.stdout), [])
    if (receipt is None or receipt['manifest']['path'] != str(manifest)
            or receipt['manifest']['sha256'] != manifest_hash
            or sha(binary) != engine_hash):
        raise ValueError('Native market inspection changed its engine or manifest')
    files(receipt)
    return receipt


def validation(rows, declared_job):
    expected = job(declared_job)
    if any(row.get('provenance', {}).get('binding', {}).get('market_inputs') != expected for row in rows):
        raise ValueError('Native admission differs from the declared dated market receipt')
